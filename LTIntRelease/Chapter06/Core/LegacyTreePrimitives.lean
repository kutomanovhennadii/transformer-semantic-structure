/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeArithmeticGates

namespace LTIntRelease.LTInt.P05

open Finset

open LTIntRelease.Literature.ModernCausal

open DenseHeads LocalMaps AnchorSimulation ProgramSimulation

open scoped BigOperators

noncomputable section

inductive TreePrimitive (d : ℕ)
  | affine (w : Fin d→ℝ) (b : ℝ)
  | product (i j : Fin d)
  | reciprocal (i : Fin d) (c : ℝ) (hc : 0<c)
  | logarithm (i : Fin d) (c : ℝ) (hc : 0<c)
  | clip (i : Fin d) (a b : ℝ) (hab : a≤b)

def TreePrimitive.eval {d : ℕ} (P : TreePrimitive d) (x : V d) : ℝ :=
  match P with
  | .affine w b=>affineValue w b x
  | .product i j=>x i*x j
  | .reciprocal i c _=>1/max c (x i)
  | .logarithm i c _=>Real.log (max c (x i))
  | .clip i a b _=>treeClip a b (x i)

def TreePrimitive.reads {d : ℕ} (P : TreePrimitive d) : Finset (Fin d) := by
  classical
  exact match P with
    | .affine w _=>univ.filter (fun i=>w i≠0)
    | .product i j=>{i,j}
    | .reciprocal i _ _=>{i}
    | .logarithm i _ _=>{i}
    | .clip i _ _ _=>{i}

def TreePrimitive.radius {d : ℕ} (P : TreePrimitive d) (R : ℝ) : ℝ :=
  match P with
  | .affine w b=>affineRadius w b R
  | .product _ _=>R^2
  | .reciprocal _ c _=>1/c
  | .logarithm _ c _=>|Real.log c|+(R+c)/c
  | .clip _ a b _=>|a|+|b|

def TreePrimitive.lip {d : ℕ} (P : TreePrimitive d) (R : ℝ) : ℝ :=
  match P with
  | .affine w _=>rowSlope w
  | .product _ _=>2*R
  | .reciprocal _ c _=>1/c^2
  | .logarithm _ c _=>1/c
  | .clip _ _ _ _=>1

theorem tree_primitive_radius_nonneg {d : ℕ} (P : TreePrimitive d)
    (R : ℝ) (hR : 0≤R) : 0≤P.radius R := by
  cases P <;> simp [TreePrimitive.radius,affineRadius,rowSlope] <;> positivity

theorem tree_primitive_lip_nonneg {d : ℕ} (P : TreePrimitive d)
    (R : ℝ) (hR : 0≤R) : 0≤P.lip R := by
  cases P <;> simp [TreePrimitive.lip,rowSlope] <;> positivity

theorem tree_floor_log_delta (c x y : ℝ) (hc : 0<c) :
    |Real.log (max c x)-Real.log (max c y)|≤|x-y|/c := by
  have H := tree_log_interval_lip c (max (max c x) (max c y)) hc
    (max c x) ⟨le_max_left _ _,le_max_left _ _⟩
    (max c y) ⟨le_max_left _ _,le_max_right _ _⟩
  rw [one_div,mul_comm,← div_eq_mul_inv] at H
  exact H.trans (div_le_div_of_nonneg_right (max_fixed_delta c x y) hc.le)

theorem tree_primitive_bound {d : ℕ} (P : TreePrimitive d) (R : ℝ)
    (hR : 0≤R) (x : V d) (hx : Cube R x) :
    |P.eval x|≤P.radius R := by
  cases P with
  | affine w b=>exact affineValue_bound w b R x hR hx
  | product i j=>
    change |x i*x j|≤R^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (hx i) (hx j) (abs_nonneg _) hR
  | reciprocal i c hc=>
    change |1/max c (x i)|≤1/c
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by norm_num) hc (le_max_left _ _)
  | logarithm i c hc=>
    change |Real.log (max c (x i))|≤|Real.log c|+(R+c)/c
    have H := tree_floor_log_delta c (x i) c hc
    rw [max_self] at H
    have h : |x i-c| ≤ |x i| + |c| := by simpa using abs_sub_le (x i) 0 c
    have h' : |x i-c|≤R+c := by
      rw [abs_of_pos hc] at h
      exact h.trans (add_le_add_right (hx i) c)
    have he : |Real.log (max c (x i))|≤
        |Real.log (max c (x i))-Real.log c|+|Real.log c| := by
      simpa using abs_add_le (Real.log (max c (x i))-Real.log c) (Real.log c)
    exact he.trans (by linarith [H,div_le_div_of_nonneg_right h' hc.le])
  | clip i a b hab=>
    change |treeClip a b (x i)|≤|a|+|b|
    have H := tree_clip_bounds a b (x i) hab
    exact abs_le.mpr ⟨by linarith [H.1,neg_abs_le a,abs_nonneg b],
      by linarith [H.2,le_abs_self b,abs_nonneg a]⟩

theorem tree_primitive_delta {d : ℕ} (P : TreePrimitive d) (R e : ℝ)
    (hR : 0≤R) (he : 0≤e) (x y : V d)
    (hx : Cube R x) (hy : Cube R y) (hxy : ∀ i,|x i-y i|≤e) :
    |P.eval x-P.eval y|≤P.lip R*e := by
  cases P with
  | affine w b=>exact affine_close w b x y e hxy
  | product i j=>
    change |x i*x j-y i*y j|≤2*R*e
    rw [show x i*x j-y i*y j=(x i-y i)*x j+y i*(x j-y j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have H:=add_le_add (mul_le_mul (hxy i) (hx j) (abs_nonneg _) he)
      (mul_le_mul (hy i) (hxy j) (abs_nonneg _) hR)
    exact H.trans_eq (by ring)
  | reciprocal i c hc=>
    change _ ≤ 1/c^2 * e
    exact (inverse_delta_floor c (x i) (y i) hc).trans
      ((div_le_div_of_nonneg_right (hxy i) (sq_nonneg c)).trans_eq (by ring))
  | logarithm i c hc=>
    change _ ≤ 1/c * e
    exact (tree_floor_log_delta c (x i) (y i) hc).trans
      ((div_le_div_of_nonneg_right (hxy i) hc.le).trans_eq (by ring))
  | clip i a b hab=>simpa [TreePrimitive.eval,TreePrimitive.lip] using (tree_clip_delta a b (x i) (y i)).trans (hxy i)

theorem tree_primitive_relu_approx {d : ℕ} (P : TreePrimitive d) (R eps : ℝ)
    (hR : 0<R) (he : 0<eps) :
    ∃ F : TreeReluSpec d,TreeReluReads F P.reads ∧
      ∀ x:V d,Cube R x→|F.value x-P.eval x|≤eps := by
  classical
  cases P with
  | affine w b=>
    refine ⟨treeReluAffine w b,?_,?_⟩
    · unfold treeReluAffine
      apply tree_relu_family_reads
      intro j i hi
      have hw : w i=0 := by simpa [TreePrimitive.reads] using hi
      simp [hw]
    · intro x hx
      rw [tree_relu_affine_eval]
      simp [TreePrimitive.eval,he.le]
  | product i j=>
    obtain ⟨F,hF,H⟩:=tree_relu_product_approx R eps hR he i j
    exact ⟨F,hF,fun x hx=>H x (hx i) (hx j)⟩
  | reciprocal i c hc=>
    let B := max R (c+1)
    have hB : c<B := (lt_add_one c).trans_le (le_max_right _ _)
    obtain ⟨F,hF,H⟩:=tree_relu_univariate_approx (fun x=>1/x) c B (1/c^2) eps hB
      (by positivity) he (tree_inverse_interval_lip c B hc)
      (treeSelector i) 0 {i} (fun k hk=>by simp [treeSelector,show k≠i by simpa using hk])
    refine ⟨F,hF,?_⟩
    intro x hx
    have hc' : treeClip c B (x i)=max c (x i) := by
      unfold treeClip
      rw [min_eq_right ((le_abs_self _).trans ((hx i).trans (le_max_left _ _)))]
    simpa [tree_selector_affine,hc',TreePrimitive.eval] using H x
  | logarithm i c hc=>
    let B := max R (c+1)
    have hB : c<B := (lt_add_one c).trans_le (le_max_right _ _)
    obtain ⟨F,hF,H⟩:=tree_relu_univariate_approx Real.log c B (1/c) eps hB
      (by positivity) he (tree_log_interval_lip c B hc)
      (treeSelector i) 0 {i} (fun k hk=>by simp [treeSelector,show k≠i by simpa using hk])
    refine ⟨F,hF,?_⟩
    intro x hx
    have hc' : treeClip c B (x i)=max c (x i) := by
      unfold treeClip
      rw [min_eq_right ((le_abs_self _).trans ((hx i).trans (le_max_left _ _)))]
    simpa [tree_selector_affine,hc',TreePrimitive.eval] using H x
  | clip i a b hab=>
    refine ⟨treeReluClip a b i,tree_relu_clip_reads a b i,?_⟩
    intro x hx
    rw [tree_relu_clip_eval a b hab]
    simp [TreePrimitive.eval,he.le]

end

end LTIntRelease.LTInt.P05

