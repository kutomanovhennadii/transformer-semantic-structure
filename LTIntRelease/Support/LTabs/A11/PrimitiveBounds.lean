/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.Primitive

/- Pure finite sums and local Lipschitz estimates. Kept independent of
   the modern implementation; the estimates agree with the transported
   existing algebra (Transport). -/
namespace LTIntRelease.LTabs.A11
open scoped BigOperators
noncomputable section

theorem affineRadius_nonneg {d : ℕ} (w : Work d) (b R : ℝ) (hR : 0 ≤ R) :
    0 ≤ affineRadius w b R :=
  add_nonneg (abs_nonneg _) (mul_nonneg (rowSlope_nonneg _) hR)

theorem affine_bound {d : ℕ} (w : Work d) (b R : ℝ) (u : Work d)
    (hu : ∀ j, |u j| ≤ R) : |affineValue w b u| ≤ affineRadius w b R := by
  unfold affineValue affineRadius rowSlope
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _))

theorem affine_close {d : ℕ} (w : Work d) (b : ℝ) (u v : Work d) (e : ℝ)
    (h : ∀ j, |u j-v j| ≤ e) :
    |affineValue w b u-affineValue w b v| ≤ rowSlope w*e := by
  unfold affineValue rowSlope
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem mean_abs_bound (i : ℕ) (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ j ≤ i, |f j| ≤ B) : |mean i f| ≤ B := by
  unfold mean
  have hd : 0 < (i:ℝ)+1 := by positivity
  rw [abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (i+1), B := Finset.sum_le_sum
      (fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp [Nat.cast_add,mul_comm]

theorem hinge_close (x y : ℝ) : |hinge x-hinge y| ≤ |x-y| := by
  unfold hinge
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left (le_of_not_ge hy),sub_zero,abs_of_nonneg hx,
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    linarith
  · rw [max_eq_left (le_of_not_ge hx),max_eq_right hy,zero_sub,abs_neg,
      abs_of_nonneg hy,abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  · simp [max_eq_left (le_of_not_ge hx),max_eq_left (le_of_not_ge hy)]

theorem rowRadius_nonneg {d : ℕ} (op : Primitive d) (R : ℝ)
    (hR : 0 ≤ R) (j : Fin d) : 0 ≤ rowRadius op R j := by
  cases op with
  | mean F => exact affineRadius_nonneg _ _ _ hR
  | hinges F => exact Finset.sum_nonneg (fun h _ =>
      mul_nonneg (abs_nonneg _) (affineRadius_nonneg _ _ _ hR))

theorem stepRadius_nonneg {d : ℕ} (op : Primitive d) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ stepRadius op R :=
  add_nonneg hR (Finset.sum_nonneg (fun j _ => rowRadius_nonneg op R hR j))

theorem step_bound {d : ℕ} (op : Primitive d) (u : Stream d) (R : ℝ)
    (hR : 0 ≤ R) (hu : Cube R u) : Cube (stepRadius op R) (step op u) := by
  intro i j
  have hsum : rowRadius op R j ≤ ∑ c, rowRadius op R c :=
    Finset.single_le_sum (fun c _ => rowRadius_nonneg op R hR c) (Finset.mem_univ j)
  have h : |step op u i j-u i j| ≤ rowRadius op R j := by
    cases op with
    | mean F =>
      simp only [step,add_sub_cancel_left,rowRadius]
      exact mean_abs_bound _ _ _ (fun t _ => affine_bound _ _ _ _ (hu t))
    | hinges F =>
      simp only [step,add_sub_cancel_left,rowRadius]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro h _
      rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ hinge _ from le_max_left 0 _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (max_le (abs_nonneg _) (le_abs_self _)).trans
        (affine_bound _ _ _ _ (hu i))
  have he : |step op u i j| ≤ |u i j|+|step op u i j-u i j| := by
    simpa using abs_add_le (u i j) (step op u i j-u i j)
  unfold stepRadius
  exact he.trans (add_le_add (hu i j) (h.trans hsum))

theorem step_close {d : ℕ} (op : Primitive d) (u v : Stream d)
    (e : ℝ) (he : 0 ≤ e) (h : Close u v e) :
    Close (step op u) (step op v) (stepLip op*e) := by
  intro i j
  have hsum : opSlope op j ≤ ∑ c, opSlope op c :=
    Finset.single_le_sum (fun c _ => opSlope_nonneg op c) (Finset.mem_univ j)
  have h0 : |(step op u i j-u i j)-(step op v i j-v i j)| ≤ opSlope op j*e := by
    cases op with
    | mean F =>
      simp only [step,add_sub_cancel_left,opSlope]
      have heq : mean i (fun t => affineValue (F.W j) (F.bias j) (u t)) -
          mean i (fun t => affineValue (F.W j) (F.bias j) (v t)) =
          mean i (fun t => affineValue (F.W j) (F.bias j) (u t) -
            affineValue (F.W j) (F.bias j) (v t)) := by
        unfold mean
        rw [←sub_div,←Finset.sum_sub_distrib]
      rw [heq]
      exact mean_abs_bound _ _ _ (fun t _ => affine_close _ _ _ _ e (h t))
    | hinges F =>
      simp only [step,add_sub_cancel_left,opSlope]
      rw [←Finset.sum_sub_distrib,Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      rw [←mul_sub,abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hinge_close _ _).trans (affine_close _ _ _ _ e (h i))) (abs_nonneg _)
  have hh : |step op u i j-step op v i j| ≤
      |u i j-v i j|+|(step op u i j-u i j)-(step op v i j-v i j)| := by
    rw [show step op u i j-step op v i j=(u i j-v i j)+
      ((step op u i j-u i j)-(step op v i j-v i j)) by ring]
    exact abs_add_le _ _
  apply hh.trans
  apply (add_le_add (h i j) (h0.trans (mul_le_mul_of_nonneg_right hsum he))).trans
  unfold stepLip
  exact le_of_eq (by ring)

end
end LTIntRelease.LTabs.A11
