/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeReluCompiler

namespace LTIntRelease.LTInt.P05

open Finset

open LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps AnchorSimulation

open scoped BigOperators

noncomputable section

def treeClip (a b x : ℝ) : ℝ := max a (min b x)

theorem tree_clip_bounds (a b x : ℝ) (hab : a≤b) :
    a≤treeClip a b x ∧ treeClip a b x≤b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem tree_clip_inside (a b x : ℝ) (hx : a≤x ∧ x≤b) :
    treeClip a b x=x := by
  unfold treeClip
  rw [min_eq_right hx.2,max_eq_right hx.1]

theorem tree_clip_relu (a b x : ℝ) (hab : a≤b) :
    a+max 0 (x-a)-max 0 (x-b)=treeClip a b x := by
  unfold treeClip
  by_cases ha : x≤a
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),
      min_eq_right (ha.trans hab),max_eq_left ha]
    ring
  · by_cases hb : x≤b
    · rw [max_eq_right (by linarith),max_eq_left (by linarith),
        min_eq_right hb,max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith),max_eq_right (by linarith),
        min_eq_left (by linarith),max_eq_right hab]
      ring

theorem tree_clip_delta (a b x y : ℝ) :
    |treeClip a b x-treeClip a b y|≤|x-y| := by
  unfold treeClip
  apply (max_fixed_delta _ _ _).trans
  have hx : min b x= -(max (-b) (-x)) := by rw [max_neg_neg]; ring
  have hy : min b y= -(max (-b) (-y)) := by rw [max_neg_neg]; ring
  rw [hx,hy,show -max (-b) (-x)- -max (-b) (-y)=
    -(max (-b) (-x)-max (-b) (-y)) by ring,abs_neg]
  simpa only [show -x - -y = -(x-y) by ring, abs_neg] using max_fixed_delta (-b) (-x) (-y)

theorem tree_spline_above (f : ℝ→ℝ) (a h : ℝ) (M : ℕ) (x : ℝ)
    (hh : 0<h) (hx : a+(M:ℝ)*h≤x) :
    treeSpline f a h M x=f (a+(M:ℝ)*h) := by
  induction M generalizing a with
  | zero=>simp [treeSpline]
  | succ M ih=>
    have hfirst : a+h≤x := by
      push_cast at hx
      nlinarith [mul_nonneg (Nat.cast_nonneg M) hh.le]
    rw [tree_spline_shift,tree_ramp_above _ ((le_div_iff₀ hh).mpr (by linarith)),
      ih (a+h) (by push_cast at hx; nlinarith)]
    push_cast
    rw [show a+h+(M:ℝ)*h=a+((M:ℝ)+1)*h by ring]
    ring

theorem tree_spline_saturation (f : ℝ→ℝ) (a h : ℝ) (M : ℕ) (x : ℝ)
    (hh : 0<h) :
    treeSpline f a h M x=treeSpline f a h M (treeClip a (a+(M:ℝ)*h) x) := by
  have hab : a≤a+(M:ℝ)*h := le_add_of_nonneg_right (by positivity)
  by_cases hx : x≤a
  · have he : treeClip a (a+(M:ℝ)*h) x=a := by
      unfold treeClip
      rw [min_eq_right (hx.trans hab),max_eq_left hx]
    rw [he,tree_spline_below f a h M x hh hx,tree_spline_below f a h M a hh le_rfl]
  · by_cases hy : a+(M:ℝ)*h≤x
    · have he : treeClip a (a+(M:ℝ)*h) x=a+(M:ℝ)*h := by
        unfold treeClip
        rw [min_eq_left hy,max_eq_right hab]
      rw [he,tree_spline_above f a h M x hh hy,
        tree_spline_above f a h M _ hh le_rfl]
    · rw [tree_clip_inside _ _ _ ⟨by linarith,by linarith⟩]

def TreeReluReads {d : ℕ} (F : TreeReluSpec d) (S : Finset (Fin d)) : Prop :=
  ∀ j i,i∉S→F.W j i=0

theorem tree_relu_family_reads {d : ℕ} {I : Type*} [Fintype I]
    (W : I→Fin d→ℝ) (b c : I→ℝ) (bias : ℝ) (S : Finset (Fin d))
    (h : ∀ j i,i∉S→W j i=0) : TreeReluReads (treeReluFamily W b c bias) S := by
  intro j i hi
  exact h _ _ hi

theorem tree_relu_scale_reads {d : ℕ} (a : ℝ) (F : TreeReluSpec d) (S : Finset (Fin d))
    (h : TreeReluReads F S) : TreeReluReads (treeReluScale a F) S := h

theorem tree_relu_add_reads {d : ℕ} (F G : TreeReluSpec d) (S : Finset (Fin d))
    (hF : TreeReluReads F S) (hG : TreeReluReads G S) : TreeReluReads (treeReluAdd F G) S := by
  unfold treeReluAdd
  apply tree_relu_family_reads
  intro j i hi
  cases j
  · exact hF _ _ hi
  · exact hG _ _ hi

theorem tree_relu_spline_reads {d : ℕ} (f : ℝ→ℝ) (a h : ℝ) (M : ℕ)
    (w : Fin d→ℝ) (b : ℝ) (S : Finset (Fin d)) (hw : ∀ i,i∉S→w i=0) :
    TreeReluReads (treeReluSpline f a h M w b) S := by
  unfold treeReluSpline
  apply tree_relu_family_reads
  intro j i hi
  rw [hw i hi,zero_div]

theorem tree_selector_affine {d : ℕ} (i : Fin d) (x : V d) :
    affineValue (treeSelector i) 0 x=x i := by
  unfold affineValue treeSelector
  simp [ite_mul]

def treeReluClip {d : ℕ} (a b : ℝ) (i : Fin d) : TreeReluSpec d :=
  treeReluFamily (fun _ : Bool=>treeSelector i)
    (fun s=>if s then -a else -b) bitSign a

theorem tree_relu_clip_eval {d : ℕ} (a b : ℝ) (hab : a≤b)
    (i : Fin d) (x : V d) :
    (treeReluClip a b i).value x=treeClip a b (x i) := by
  rw [treeReluClip,tree_relu_family_eval,Fintype.sum_bool]
  unfold affineValue
  simp [bitSign,treeSelector,ite_mul]
  have H:=tree_clip_relu a b (x i) hab
  rw [show -a + x i = x i - a by ring, show -b + x i = x i - b by ring]
  linarith only [H]

theorem tree_relu_clip_reads {d : ℕ} (a b : ℝ) (i : Fin d) :
    TreeReluReads (treeReluClip a b i) {i} := by
  unfold treeReluClip
  apply tree_relu_family_reads
  intro j k hk
  simp [treeSelector,show k≠i by simpa using hk]

theorem tree_relu_univariate_approx {d : ℕ} (f : ℝ→ℝ) (a b L eps : ℝ)
    (hab : a<b) (hL : 0≤L) (he : 0<eps) (hLip : TreeIntervalLip f a b L)
    (w : Fin d→ℝ) (bias : ℝ) (S : Finset (Fin d)) (hw : ∀ i,i∉S→w i=0) :
    ∃ F : TreeReluSpec d,TreeReluReads F S ∧
      ∀ x,|F.value x-f (treeClip a b (affineValue w bias x))|≤eps := by
  obtain ⟨M,hM,H⟩:=tree_spline_approx_exists f a b L eps hab hL he hLip
  let h := (b-a)/(M:ℝ)
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hh : 0<h := div_pos (sub_pos.mpr hab) hm
  have hEnd : a+(M:ℝ)*h=b := by dsimp [h]; field_simp [hm.ne']
  refine ⟨treeReluSpline f a h M w bias,tree_relu_spline_reads f a h M w bias S hw,?_⟩
  intro x
  rw [tree_relu_spline_eval f a h M hh.ne',tree_spline_saturation f a h M _ hh,hEnd]
  exact H _ (tree_clip_bounds a b _ hab.le)

theorem tree_relu_product_approx {d : ℕ} (R eps : ℝ) (hR : 0<R) (he : 0<eps)
    (i j : Fin d) :
    ∃ F : TreeReluSpec d,TreeReluReads F {i,j} ∧
      ∀ x:V d, |x i|≤R→|x j|≤R→|F.value x-x i*x j|≤eps := by
  let wp : Fin d→ℝ := fun k=>treeSelector i k+treeSelector j k
  let wm : Fin d→ℝ := fun k=>treeSelector i k-treeSelector j k
  have hp (k : Fin d) (hk : k∉({i,j}:Finset (Fin d))) : wp k=0 := by
    simp [wp,treeSelector] at hk ⊢
    simp [hk.1,hk.2]
  have hneg (k : Fin d) (hk : k∉({i,j}:Finset (Fin d))) : wm k=0 := by
    simp [wm,treeSelector] at hk ⊢
    simp [hk.1,hk.2]
  obtain ⟨P,hP,HP⟩:=tree_relu_univariate_approx (fun x=>x^2) (-2*R) (2*R) (4*R)
    eps (by linarith) (by positivity) he (by convert tree_square_interval_lip (2*R) (by positivity) using 1 <;> ring)
    wp 0 {i,j} hp
  obtain ⟨M,hM,HM⟩:=tree_relu_univariate_approx (fun x=>x^2) (-2*R) (2*R) (4*R)
    eps (by linarith) (by positivity) he (by convert tree_square_interval_lip (2*R) (by positivity) using 1 <;> ring)
    wm 0 {i,j} hneg
  refine ⟨treeReluScale (1/4) (treeReluAdd P (treeReluScale (-1) M)),
    tree_relu_scale_reads _ _ _ (tree_relu_add_reads _ _ _ hP (tree_relu_scale_reads _ _ _ hM)),?_⟩
  intro x hi hj
  have hwp : affineValue wp 0 x=x i+x j := by
    unfold wp affineValue
    simp [add_mul,Finset.sum_add_distrib,treeSelector,ite_mul]
  have hwm : affineValue wm 0 x=x i-x j := by
    unfold wm affineValue
    simp [sub_mul,Finset.sum_sub_distrib,treeSelector,ite_mul]
  have hpc : treeClip (-2*R) (2*R) (x i+x j)=x i+x j :=
    tree_clip_inside _ _ _ ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hj).1],
      by linarith [(abs_le.mp hi).2,(abs_le.mp hj).2]⟩
  have hmc : treeClip (-2*R) (2*R) (x i-x j)=x i-x j :=
    tree_clip_inside _ _ _ ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hj).2],
      by linarith [(abs_le.mp hi).2,(abs_le.mp hj).1]⟩
  have hp' := HP x
  have hm' := HM x
  rw [hwp,hpc] at hp'
  rw [hwm,hmc] at hm'
  rw [tree_relu_scale_eval,tree_relu_add_eval,tree_relu_scale_eval,
    show (1/4)*(P.value x+(-1)*M.value x)-x i*x j=
      (1/4)*((P.value x-(x i+x j)^2)-(M.value x-(x i-x j)^2)) by ring,
    abs_mul,abs_of_nonneg (by norm_num : 0≤(1:ℝ)/4)]
  have H := (abs_sub _ _).trans (add_le_add hp' hm')
  nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(1:ℝ)/4 by norm_num)]

end

end LTIntRelease.LTInt.P05

