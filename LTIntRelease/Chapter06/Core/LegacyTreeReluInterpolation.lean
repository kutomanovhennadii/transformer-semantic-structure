/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeTokenEmbedding

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

def treeRamp (x : ℝ) := max 0 x-max 0 (x-1)

theorem tree_ramp_below (x : ℝ) (h : x≤0) : treeRamp x=0 := by
  unfold treeRamp
  rw [max_eq_left h,max_eq_left (by linarith)]
  ring

theorem tree_ramp_above (x : ℝ) (h : 1≤x) : treeRamp x=1 := by
  unfold treeRamp
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem tree_ramp_middle (x : ℝ) (h : 0≤x ∧ x≤1) : treeRamp x=x := by
  unfold treeRamp
  rw [max_eq_right h.1,max_eq_left (by linarith [h.2])]
  ring

def treeSpline (f : ℝ→ℝ) (a h : ℝ) (M : ℕ) (x : ℝ) :=
  f a+∑ k∈range M,
    (f (a+(k+1:ℕ)*h)-f (a+(k:ℝ)*h))*treeRamp ((x-a-(k:ℝ)*h)/h)

theorem tree_spline_zero (f : ℝ→ℝ) (a h x : ℝ) : treeSpline f a h 0 x=f a := by
  simp [treeSpline]

theorem tree_spline_below (f : ℝ→ℝ) (a h : ℝ) (M : ℕ) (x : ℝ)
    (hh : 0<h) (hx : x≤a) :
    treeSpline f a h M x=f a := by
  unfold treeSpline
  have H : (∑ k∈range M,
      (f (a+(k+1:ℕ)*h)-f (a+(k:ℝ)*h))*treeRamp ((x-a-(k:ℝ)*h)/h))=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [tree_ramp_below _ (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [mul_nonneg (Nat.cast_nonneg k) hh.le]) hh.le),mul_zero]
  rw [H,add_zero]

theorem tree_spline_shift (f : ℝ→ℝ) (a h : ℝ) (M : ℕ) (x : ℝ) :
    treeSpline f a h (M+1) x=
      f a+(f (a+h)-f a)*treeRamp ((x-a)/h)+
        (treeSpline f (a+h) h M x-f (a+h)) := by
  unfold treeSpline
  rw [Finset.sum_range_succ']
  have H (k : ℕ) :
      (f (a+((k+1)+1:ℕ)*h)-f (a+(k+1:ℕ)*h))*
        treeRamp ((x-a-(k+1:ℕ)*h)/h)=
      (f (a+h+(k+1:ℕ)*h)-f (a+h+(k:ℝ)*h))*
        treeRamp ((x-(a+h)-(k:ℝ)*h)/h) := by
    push_cast
    congr 2 <;> ring
  simp_rw [H]
  push_cast
  simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero,Nat.cast_one,one_mul]
  ring

def TreeIntervalLip (f : ℝ→ℝ) (a b L : ℝ) : Prop :=
  ∀ x∈Set.Icc a b,∀ y∈Set.Icc a b,|f x-f y|≤L*|x-y|

theorem tree_linear_interpolation_error (f : ℝ→ℝ) (a h L x : ℝ)
    (hh : 0<h) (hL : 0≤L) (hx : a≤x ∧ x≤a+h)
    (hLip : TreeIntervalLip f a (a+h) L) :
    |f a+(f (a+h)-f a)*((x-a)/h)-f x|≤L*h := by
  let t := (x-a)/h
  have ht : 0≤t ∧ t≤1 :=
    ⟨div_nonneg (by linarith [hx.1]) hh.le,(div_le_iff₀ hh).mpr (by linarith [hx.2])⟩
  have hA := hLip a ⟨le_rfl,by linarith⟩ x hx
  have hB := hLip (a+h) ⟨by linarith,le_rfl⟩ x hx
  have hA' : |f a-f x|≤L*h := by
    apply hA.trans
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩) hL
  have hB' : |f (a+h)-f x|≤L*h := by
    apply hB.trans
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩) hL
  change |f a+(f (a+h)-f a)*t-f x|≤_
  rw [show f a+(f (a+h)-f a)*t-f x=(1-t)*(f a-f x)+t*(f (a+h)-f x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  have H:=add_le_add (mul_le_mul_of_nonneg_left hA' (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hB' ht.1)
  exact H.trans_eq (by ring)

theorem tree_spline_error (f : ℝ→ℝ) (a h L : ℝ) (M : ℕ) (x : ℝ)
    (hh : 0<h) (hL : 0≤L) (hx : a≤x ∧ x≤a+(M:ℝ)*h)
    (hLip : TreeIntervalLip f a (a+(M:ℝ)*h) L) :
    |treeSpline f a h M x-f x|≤L*h := by
  induction M generalizing a with
  | zero=>
    have he : x=a := by push_cast at hx; linarith [hx.1,hx.2]
    rw [tree_spline_zero,he,sub_self,abs_zero]
    positivity
  | succ M ih=>
    rw [tree_spline_shift]
    by_cases hfirst : x≤a+h
    · rw [tree_spline_below f (a+h) h M x hh hfirst,sub_self,add_zero]
      have ht : 0≤(x-a)/h ∧ (x-a)/h≤1 :=
        ⟨div_nonneg (by linarith [hx.1]) hh.le,(div_le_iff₀ hh).mpr (by linarith)⟩
      rw [tree_ramp_middle _ ht]
      apply tree_linear_interpolation_error f a h L x hh hL ⟨hx.1,hfirst⟩
      intro u hu v hv
      apply hLip u ⟨hu.1,?_⟩ v ⟨hv.1,?_⟩ <;>
        push_cast <;> nlinarith [hu.2,hv.2,mul_nonneg (Nat.cast_nonneg M) hh.le]
    · have ht : 1≤(x-a)/h := (le_div_iff₀ hh).mpr (by linarith)
      rw [tree_ramp_above _ ht]
      rw [show f a+(f (a+h)-f a)*1+(treeSpline f (a+h) h M x-f (a+h))=
        treeSpline f (a+h) h M x by ring]
      refine ih (a+h) ⟨by linarith,?_⟩ ?_
      · push_cast at hx
        nlinarith [hx.2]
      · intro u hu v hv
        apply hLip u ⟨by linarith [hu.1],?_⟩ v ⟨by linarith [hv.1],?_⟩ <;>
          push_cast <;> nlinarith [hu.2,hv.2]

theorem tree_spline_approx_exists (f : ℝ→ℝ) (a b L eps : ℝ)
    (hab : a<b) (hL : 0≤L) (he : 0<eps) (hLip : TreeIntervalLip f a b L) :
    ∃ M : ℕ,0<M ∧
      ∀ x∈Set.Icc a b,|treeSpline f a ((b-a)/(M:ℝ)) M x-f x|≤eps := by
  obtain ⟨M,hM⟩:=exists_nat_gt (max 1 (L*(b-a)/eps))
  have hm : 0<M := by exact_mod_cast (show 0<(M:ℝ) by linarith [le_max_left 1 (L*(b-a)/eps)])
  have hmR : 0<(M:ℝ) := by exact_mod_cast hm
  let h := (b-a)/(M:ℝ)
  have hh : 0<h := div_pos (sub_pos.mpr hab) hmR
  have hb : a+(M:ℝ)*h=b := by dsimp [h]; field_simp [hmR.ne']
  refine ⟨M,hm,?_⟩
  intro x hx
  have H := tree_spline_error f a h L M x hh hL ⟨hx.1,by rw [hb]; exact hx.2⟩
    (by rw [hb]; exact hLip)
  apply H.trans
  have hM' : L*(b-a)/eps<(M:ℝ) :=
    (le_max_right 1 _).trans_lt hM
  have H' := (div_lt_iff₀ he).mp hM'
  dsimp [h]
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hmR).mpr (by linarith)

-- The three univariate functions used in the rational program have
-- elementary Lipschitz certificates on the required compact intervals.

theorem tree_square_interval_lip (R : ℝ) (hR : 0≤R) :
    TreeIntervalLip (fun x=>x^2) (-R) R (2*R) := by
  intro x hx y hy
  rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]
  have h : |x+y|≤2*R := abs_le.mpr ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

theorem tree_inverse_interval_lip (a b : ℝ) (ha : 0<a) :
    TreeIntervalLip (fun x=>1/x) a b (1/a^2) := by
  intro x hx y hy
  have hx' : 0<x := ha.trans_le hx.1
  have hy' : 0<y := ha.trans_le hy.1
  rw [show 1/x-1/y=(y-x)/(x*y) by field_simp [hx'.ne',hy'.ne'],
    abs_div,abs_sub_comm,abs_of_pos (mul_pos hx' hy')]
  have hxy : a^2≤x*y := by rw [pow_two]; exact mul_le_mul hx.1 hy.1 ha.le hx'.le
  rw [one_div, mul_comm (a^2)⁻¹, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hxy

theorem tree_log_upper_difference (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    Real.log x-Real.log y≤(x-y)/y := by
  have H:=Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at H
  exact H.trans_eq (by field_simp [hy.ne'])

theorem tree_log_interval_lip (a b : ℝ) (ha : 0<a) :
    TreeIntervalLip Real.log a b (1/a) := by
  intro x hx y hy
  have hx' : 0<x := ha.trans_le hx.1
  have hy' : 0<y := ha.trans_le hy.1
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx' h)),
      neg_sub,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,one_div,mul_comm]
    exact (tree_log_upper_difference y x hy' hx').trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr h) ha hx.1)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy' h)),
      abs_of_nonneg (sub_nonneg.mpr h),one_div,mul_comm]
    exact (tree_log_upper_difference x y hx' hy').trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr h) ha hy.1)

end

end LTIntRelease.LTInt.P05

