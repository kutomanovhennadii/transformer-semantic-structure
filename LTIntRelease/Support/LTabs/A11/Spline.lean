/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A11.PrimitiveBounds

/- Scalar piecewise affine interpolation. The proof is independent of
   the activation and of the transformer realizing these elementary hinges. -/
namespace LTIntRelease.LTabs.A11
noncomputable section

def slope (x v : ℕ → ℝ) (j : ℕ) : ℝ :=
  (v (j+1)-v j)/(x (j+1)-x j)

def previousSlope (x v : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else slope x v (n-1)

def spline (x v : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => v 0
  | n+1, t => spline x v n t +
      (slope x v n-previousSlope x v n)*hinge (t-x n)

theorem slope_mul_delta (x v : ℕ → ℝ) (hx : StrictMono x) (n : ℕ) :
    slope x v n*(x (n+1)-x n) = v (n+1)-v n := by
  unfold slope
  have h : x (n+1)-x n ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hx (Nat.lt_succ_self n)))
  field_simp [h]

-- n hinges plus the constant term interpolate n+1 nodes.
theorem spline_tail (x v : ℕ → ℝ) (hx : StrictMono x) (n : ℕ)
    (t : ℝ) (ht : x n ≤ t) :
    spline x v n t = v n + previousSlope x v n*(t-x n) := by
  induction n with
  | zero => simp [spline,previousSlope]
  | succ n ih =>
    have hn : x n ≤ t := (hx.monotone (Nat.le_succ n)).trans ht
    have hdelta := slope_mul_delta x v hx n
    rw [spline,ih hn]
    rw [hinge,max_eq_right (sub_nonneg.mpr hn)]
    simp only [previousSlope,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    linarith only [hdelta]

theorem spline_nodes (x v : ℕ → ℝ) (hx : StrictMono x)
    (n j : ℕ) (hj : j ≤ n) : spline x v n (x j)=v j := by
  induction n with
  | zero =>
    have : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · rw [spline,ih h,hinge,max_eq_left (sub_nonpos.mpr (hx.monotone h)),
        mul_zero,add_zero]
    · have he : j=n+1 := by omega
      subst j
      rw [spline_tail x v hx (n+1) (x (n+1)) le_rfl,sub_self,mul_zero,add_zero]

theorem spline_sum (x v : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    spline x v n t = v 0 + ∑ j ∈ Finset.range n,
      (slope x v j-previousSlope x v j)*hinge (t-x j) := by
  induction n with
  | zero => simp [spline]
  | succ n ih => rw [spline,ih,Finset.sum_range_succ,add_assoc]

theorem vector_spline_nodes {O : Type*} (x : ℕ → ℝ) (v : ℕ → O → ℝ)
    (hx : StrictMono x) (n j : ℕ) (hj : j ≤ n) :
    (fun b => spline x (fun i => v i b) n (x j)) = v j := by
  funext b
  exact spline_nodes x (fun i => v i b) hx n j hj

end
end LTIntRelease.LTabs.A11
