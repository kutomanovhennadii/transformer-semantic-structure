/- Auxiliary lemmas for Sections 6.4-6.7: the projections of Definition 602 and the computation of an
event graph. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section04.Lemmas.Tables

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v w

/-- The square of the norm of a weighted sum. -/
theorem weighted_sum_sq_le {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (v : ι → E) :
    ‖∑ i ∈ t, w i • v i‖ ^ 2 ≤ (∑ i ∈ t, w i) * ∑ i ∈ t, w i * ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ t, w i • v i‖ ≤ ∑ i ∈ t, w i * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul t hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => by ring)

/-- A deviation from the weighted mean is bounded by the variance. -/
theorem centered_value_le {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (q : ι → E)
    (hq : ∑ i, p i • q i = 0) (i : ι) :
    p i * ‖q i‖ ^ 2 ≤ (1 - p i) * ∑ k, p k * ‖q k‖ ^ 2 := by
  classical
  have h1 : p i • q i = -∑ k ∈ univ.erase i, p k • q k := by
    rw [eq_neg_iff_add_eq_zero]
    exact (add_sum_erase univ (fun k => p k • q k) (mem_univ i)).trans hq
  have h2 := weighted_sum_sq_le (univ.erase i) p (fun k _ => hp k) q
  have h3 : ∑ k ∈ univ.erase i, p k = 1 - p i := by
    rw [← hs, ← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
  have h4 : ∑ k ∈ univ.erase i, p k * ‖q k‖ ^ 2 = ∑ k, p k * ‖q k‖ ^ 2 - p i * ‖q i‖ ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ i), add_sub_cancel_left]
  have h5 : ‖∑ k ∈ univ.erase i, p k • q k‖ ^ 2 = p i ^ 2 * ‖q i‖ ^ 2 := by
    rw [← norm_neg, ← h1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h5, h3, h4] at h2
  have h6 : p i ^ 2 * ‖q i‖ ^ 2 + (1 - p i) * (p i * ‖q i‖ ^ 2) = p i * ‖q i‖ ^ 2 := by ring
  rw [mul_sub] at h2
  linarith

/-- The decomposition into the variance and the squared bias. -/
theorem variance_and_bias {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ι → ℝ) (hs : ∑ i, p i = 1) (q : ι → E)
    (hq : ∑ i, p i • q i = 0) (g : E) :
    ∑ i, p i * ‖q i + g‖ ^ 2 = ∑ i, p i * ‖q i‖ ^ 2 + ‖g‖ ^ 2 := by
  have h1 : ∀ i, p i * ‖q i + g‖ ^ 2 =
      p i * ‖q i‖ ^ 2 + 2 * inner (𝕜 := ℝ) (p i • q i) g + p i * ‖g‖ ^ 2 := by
    intro i
    rw [norm_add_sq_real, real_inner_smul_left]
    ring
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_inner, hq,
    inner_zero_left, mul_zero, add_zero, ← sum_mul, hs, one_mul]

/-- Two weighted sums commute. -/
theorem weighted_sums_comm {X C : Type*} [Fintype X] [Fintype C] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (a : X → ℝ) (k : C → ℝ) (Z : X → C → E) :
    ∑ y, a y • ∑ c, k c • Z y c = ∑ c, k c • ∑ y, a y • Z y c := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun y _ => by rw [mul_comm]

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

theorem mass_pos (s : S₀) : 0 < D.mass s := by
  obtain ⟨x, rfl⟩ := D.onto s
  exact price_valueMass_pos D.μ_pos D.S x

theorem mass_le_one (s : S₀) : D.mass s ≤ 1 := price_valueMass_le_one D.μ_pos D.μ_sum D.S s

open Classical in
theorem sum_by_class {M : Type*} [AddCommMonoid M] (f : X → M) :
    ∑ x, f x = ∑ s, ∑ x ∈ univ.filter (fun x => D.S x = s), f x :=
  (Finset.sum_fiberwise univ D.S f).symm

/-- The sum of a function of the class. -/
theorem sum_class_function (φ : S₀ → ℝ) : ∑ x, D.μ x * φ (D.S x) = ∑ s, D.mass s * φ s := by
  classical
  rw [D.sum_by_class]
  refine sum_congr rfl fun s _ => ?_
  have h1 : D.mass s = ∑ x ∈ univ.filter (fun x => D.S x = s), D.μ x := by
    unfold mass valueMass
    exact sum_congr (by ext y; simp only [mem_filter]) fun _ _ => rfl
  rw [h1, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]

theorem mass_sum : ∑ s, D.mass s = 1 := by
  have h1 := D.sum_class_function (fun _ => 1)
  simp only [mul_one] at h1
  rw [← h1, D.μ_sum]

section Linear
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Classical in
/-- The weights of the class mean. -/
def aC (s : S₀) (y : X) : ℝ := if D.S y = s then (D.mass s)⁻¹ * D.μ y else 0

theorem classMean_eq (g : X → E) (s : S₀) : D.classMean g s = ∑ y, D.aC s y • g y := by
  classical
  unfold classMean aC
  rw [smul_sum, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : D.S y = s
  · rw [if_pos h, if_pos h, smul_smul]
  · rw [if_neg h, if_neg h, zero_smul]

theorem classMean_congr {g g' : X → E} {s : S₀} (h : ∀ x, D.S x = s → g x = g' x) :
    D.classMean g s = D.classMean g' s := by
  classical
  unfold classMean
  congr 1
  exact sum_congr rfl fun x hx => by rw [h x (mem_filter.1 hx).2]

theorem classMean_const (e : E) (s : S₀) : D.classMean (fun _ => e) s = e := by
  classical
  unfold classMean
  rw [← sum_smul, smul_smul]
  have h1 : (D.mass s)⁻¹ * ∑ x ∈ univ.filter (fun x => D.S x = s), D.μ x = 1 := by
    have h2 : ∑ x ∈ univ.filter (fun x => D.S x = s), D.μ x = D.mass s := by
      unfold mass valueMass
      exact sum_congr (by ext y; simp only [mem_filter]) fun _ _ => rfl
    rw [h2, inv_mul_cancel₀ (D.mass_pos s).ne']
  rw [h1, one_smul]

/-- The class mean of a function of the class. -/
theorem classMean_class (φ : S₀ → E) (s : S₀) : D.classMean (fun x => φ (D.S x)) s = φ s :=
  (D.classMean_congr (g' := fun _ => φ s) fun x hx => by rw [hx]).trans (D.classMean_const _ _)

theorem classMean_sub (g g' : X → E) (s : S₀) :
    D.classMean (fun x => g x - g' x) s = D.classMean g s - D.classMean g' s := by
  simp only [classMean_eq, smul_sub, sum_sub_distrib]

theorem mean_const (e : E) : D.mean (fun _ => e) = e := by
  unfold mean
  rw [← sum_smul, D.μ_sum, one_smul]

theorem mean_sub (g g' : X → E) : D.mean (fun x => g x - g' x) = D.mean g - D.mean g' := by
  simp only [mean, smul_sub, sum_sub_distrib]

/-- The mean is the mean of the class means. -/
theorem mean_eq_classes (g : X → E) : D.mean g = ∑ s, D.mass s • D.classMean g s := by
  classical
  unfold mean
  rw [D.sum_by_class]
  refine sum_congr rfl fun s _ => ?_
  unfold classMean
  rw [smul_smul, mul_inv_cancel₀ (D.mass_pos s).ne', one_smul]

theorem PU_congr {g g' : X → E} (h : ∀ s, D.classMean g s = D.classMean g' s) : D.PU g = D.PU g' := by
  funext x
  unfold PU
  rw [h, mean_eq_classes, mean_eq_classes, sum_congr rfl fun s _ => by rw [h s]]

open Classical in
/-- The kernel of `P_U`. -/
def kU (x y : X) : ℝ := D.aC (D.S x) y - D.μ y

open Classical in
/-- The kernel of `P_C⁰`. -/
def kC (c c' : C) : ℝ := (if c' = c then 1 else 0) - D.ν c'

theorem PU_eq (g : X → E) (x : X) : D.PU g x = ∑ y, D.kU x y • g y := by
  simp only [PU, kU, classMean_eq, mean, sub_smul, sum_sub_distrib]

theorem PC_eq (h : C → E) (c : C) : D.PC h c = ∑ c', D.kC c c' • h c' := by
  classical
  simp only [PC, kC, sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ,
    if_true]

theorem kU_sum (x : X) : ∑ y, D.kU x y = 0 := by
  have h1 := D.PU_eq (fun _ => (1 : ℝ)) x
  simp only [smul_eq_mul, mul_one] at h1
  rw [← h1, PU, classMean_const, mean_const, sub_self]

theorem kC_sum (c : C) : ∑ c', D.kC c c' = 0 := by
  have h1 := D.PC_eq (fun _ => (1 : ℝ)) c
  simp only [smul_eq_mul, mul_one, PC, D.ν_sum, sub_self] at h1
  exact h1.symm

open Classical in
/-- The kernel of the projection onto a space of differences. -/
def kernel : Difference → X → C → X → C → ℝ
  | .U => fun x c y c' => if c' = c then D.kU x y else 0
  | .C => fun x c y c' => if y = x then D.kC c c' else 0
  | .Q => fun x c y c' => D.kU x y * D.kC c c'

theorem project_eq (p : Difference) (Z : X → C → E) (x : X) (c : C) :
    D.project p Z x c = ∑ y, ∑ c', D.kernel p x c y c' • Z y c' := by
  classical
  cases p
  · show D.PU (fun y => Z y c) x = _
    rw [PU_eq]
    refine sum_congr rfl fun y _ => ?_
    simp only [kernel, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
  · show D.PC (Z x) c = _
    rw [PC_eq, Finset.sum_eq_single x]
    · refine sum_congr rfl fun c' _ => ?_
      simp only [kernel, if_true]
    · intro y _ hy
      refine sum_eq_zero fun c' _ => ?_
      simp only [kernel, if_neg hy, zero_smul]
    · intro h
      exact absurd (mem_univ x) h
  · show D.PU (fun y => D.PC (Z y) c) x = _
    rw [PU_eq]
    refine sum_congr rfl fun y _ => ?_
    rw [PC_eq, smul_sum]
    exact sum_congr rfl fun c' _ => smul_smul _ _ _

theorem kernel_sum (p : Difference) (x : X) (c : C) : ∑ y, ∑ c', D.kernel p x c y c' = 0 := by
  classical
  cases p
  · simp only [kernel, sum_ite_eq', mem_univ, if_true]
    exact D.kU_sum x
  · rw [Finset.sum_eq_single x]
    · simp only [kernel, if_true]
      exact D.kC_sum c
    · intro y _ hy
      refine sum_eq_zero fun c' _ => ?_
      simp only [kernel, if_neg hy]
    · intro h
      exact absurd (mem_univ x) h
  · simp only [kernel, ← mul_sum, D.kC_sum, mul_zero, sum_const_zero]

theorem project_sub (p : Difference) (Z Z' : X → C → E) :
    D.project p (Z - Z') = D.project p Z - D.project p Z' := by
  funext x c
  simp only [Pi.sub_apply, project_eq, smul_sub, sum_sub_distrib]

theorem project_add (p : Difference) (Z Z' : X → C → E) :
    D.project p (Z + Z') = D.project p Z + D.project p Z' := by
  funext x c
  simp only [Pi.add_apply, project_eq, smul_add, sum_add_distrib]

theorem project_map (p : Difference) (L : E →ₗ[ℝ] F) (Z : X → C → E) (x : X) (c : C) :
    D.project p (fun x c => L (Z x c)) x c = L (D.project p Z x c) := by
  simp only [project_eq, map_sum, map_smul]

theorem project_const (p : Difference) (e : E) : D.project p (fun _ _ => e) = 0 := by
  funext x c
  simp only [project_eq, ← sum_smul, kernel_sum, zero_smul, Pi.zero_apply]

/-- An affine combination of tables with zero projections has a zero projection. -/
theorem project_affine (p : Difference) {ι : Type*} (s : Finset ι) {B : ι → Type*}
    [∀ i, AddCommGroup (B i)] [∀ i, Module ℝ (B i)] (b : E) (L : ∀ i, B i →ₗ[ℝ] E)
    (Z : ∀ i, X → C → B i) (h : ∀ i ∈ s, D.project p (Z i) = 0) {F : X → C → E}
    (hF : ∀ x c, F x c = b + ∑ i ∈ s, L i (Z i x c)) : D.project p F = 0 := by
  have h1 : F = (fun _ _ => b) + fun x c => ∑ i ∈ s, L i (Z i x c) := by
    funext x c
    exact hF x c
  rw [h1, project_add, project_const, zero_add]
  funext x c
  rw [project_eq]
  have h2 : ∀ i ∈ s, ∑ y, ∑ c', D.kernel p x c y c' • L i (Z i y c') = 0 := by
    intro i hi
    have h3 := D.project_map p (L i) (Z i) x c
    rw [h i hi, project_eq] at h3
    rw [h3]
    exact map_zero (L i)
  have h4 : ∀ y, ∑ c', D.kernel p x c y c' • ∑ i ∈ s, L i (Z i y c') =
      ∑ i ∈ s, ∑ c', D.kernel p x c y c' • L i (Z i y c') := by
    intro y
    rw [sum_comm]
    exact sum_congr rfl fun c' _ => smul_sum
  rw [sum_congr rfl fun y _ => h4 y, sum_comm]
  exact sum_eq_zero h2

/-- `Q` annihilates a table that does not depend on the prefix. -/
theorem Q_context (h : C → E) : D.Q (fun _ c => h c) = 0 := by
  funext x c
  show D.PU (fun _ => D.PC h c) x = 0
  rw [PU, classMean_const, mean_const, sub_self]

/-- `Q` annihilates a table that does not depend on the context. -/
theorem Q_prefix (g : X → E) : D.Q (fun x _ => g x) = 0 := by
  funext x c
  have h1 : (fun y => D.PC (fun _ : C => g y) c) = fun _ => (0 : E) := by
    funext y
    rw [PC, ← sum_smul, D.ν_sum, one_smul, sub_self]
  show D.PU (fun y => D.PC (fun _ : C => g y) c) x = 0
  rw [h1, PU, classMean_const, mean_const, sub_self]

theorem PC_sub (h h' : C → E) (c : C) : D.PC (fun c => h c - h' c) c = D.PC h c - D.PC h' c := by
  simp only [PC_eq, smul_sub, sum_sub_distrib]

theorem PC_classMean (Z : X → C → E) (s : S₀) (c : C) :
    D.classMean (fun y => D.PC (Z y) c) s = D.PC (fun c => D.classMean (fun y => Z y c) s) c := by
  simp only [classMean_eq, PC_eq]
  exact weighted_sums_comm _ _ _

theorem PC_mean (Z : X → C → E) (c : C) :
    D.mean (fun y => D.PC (Z y) c) = D.PC (fun c => D.mean (fun y => Z y c)) c := by
  simp only [mean, PC_eq]
  exact weighted_sums_comm _ _ _

/-- The rows of `Q Z` through the class means. -/
theorem Q_row (Z : X → C → E) (x : X) (c : C) : D.Q Z x c =
    D.PC (fun c => D.classMean (fun y => Z y c) (D.S x) - D.mean (fun y => Z y c)) c := by
  rw [PC_sub, ← PC_classMean, ← PC_mean]
  rfl

end Linear

section Norms
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tnorm_nonneg (Z : X → C → E) : 0 ≤ D.tnorm Z := Real.sqrt_nonneg _

theorem cnorm_nonneg (h : C → E) : 0 ≤ D.cnorm h := Real.sqrt_nonneg _

theorem cnorm_sq (h : C → E) : D.cnorm h ^ 2 = ∑ c, D.ν c * ‖h c‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (D.ν_pos c).le (sq_nonneg _))

theorem tnorm_sq (Z : X → C → E) : D.tnorm Z ^ 2 = ∑ x, ∑ c, D.μ x * D.ν c * ‖Z x c‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (D.μ_pos x).le (D.ν_pos c).le) (sq_nonneg _))

theorem tnorm_sq_rows (Z : X → C → E) : D.tnorm Z ^ 2 = ∑ x, D.μ x * D.cnorm (Z x) ^ 2 := by
  rw [tnorm_sq]
  refine sum_congr rfl fun x _ => ?_
  rw [cnorm_sq, mul_sum]
  exact sum_congr rfl fun c _ => mul_assoc _ _ _

/-- The norm of a table that depends on the class only. -/
theorem tnorm_sq_class (h : S₀ → C → E) :
    D.tnorm (fun x => h (D.S x)) ^ 2 = ∑ s, D.mass s * D.cnorm (h s) ^ 2 := by
  rw [tnorm_sq_rows]
  exact D.sum_class_function fun s => D.cnorm (h s) ^ 2

theorem tnorm_add_le (Z Z' : X → C → E) : D.tnorm (Z + Z') ≤ D.tnorm Z + D.tnorm Z' :=
  joint_gap_tableNorm_add_le (fun x => (D.μ_pos x).le) D.ν (fun c => (D.ν_pos c).le) Z Z'

theorem tnorm_neg (Z : X → C → E) : D.tnorm (-Z) = D.tnorm Z := by
  unfold tnorm tableNorm
  simp only [Pi.neg_apply, norm_neg]

theorem tnorm_sub_comm (Z Z' : X → C → E) : D.tnorm (Z - Z') = D.tnorm (Z' - Z) := by
  rw [← tnorm_neg, neg_sub]

theorem tnorm_triangle (Z Z' : X → C → E) : D.tnorm Z ≤ D.tnorm Z' + D.tnorm (Z - Z') := by
  have h1 := D.tnorm_add_le Z' (Z - Z')
  rwa [add_sub_cancel] at h1

theorem tnorm_sub_le (Z Z' : X → C → E) : D.tnorm (Z - Z') ≤ D.tnorm Z + D.tnorm Z' := by
  have h1 := D.tnorm_add_le Z (-Z')
  rwa [tnorm_neg, ← sub_eq_add_neg] at h1

theorem tnorm_zero : D.tnorm (0 : X → C → E) = 0 := by
  unfold tnorm tableNorm
  simp

theorem tnorm_eq_zero {Z : X → C → E} (h : D.tnorm Z = 0) : Z = 0 := by
  have h1 := D.tnorm_sq Z
  rw [h, zero_pow two_ne_zero] at h1
  funext x c
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (D.μ_pos x).le (D.ν_pos c).le) (sq_nonneg ‖Z x c‖)).1 h1.symm x (mem_univ x)
  have h3 := (sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg (mul_nonneg (D.μ_pos x).le (D.ν_pos c).le) (sq_nonneg ‖Z x c‖)).1 h2 c (mem_univ c)
  have h4 := (mul_eq_zero.1 h3).resolve_left (mul_pos (D.μ_pos x) (D.ν_pos c)).ne'
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

theorem cnorm_add_le (h h' : C → E) : D.cnorm (fun c => h c + h' c) ≤ D.cnorm h + D.cnorm h' :=
  joint_gap_rowNorm_add_le (fun c => (D.ν_pos c).le) h h'

theorem cnorm_neg (h : C → E) : D.cnorm (fun c => -h c) = D.cnorm h := by
  unfold cnorm rowNorm
  simp only [norm_neg]

/-- The class means are a contraction. -/
theorem tnorm_classMean_le (Z : X → C → E) :
    D.tnorm (fun x c => D.classMean (fun y => Z y c) (D.S x)) ≤ D.tnorm Z := by
  classical
  refine price_le_of_sq_le (D.tnorm_nonneg _) ?_
  rw [tnorm_sq, tnorm_sq, sum_comm, sum_comm (f := fun x c => D.μ x * D.ν c * ‖Z x c‖ ^ 2)]
  refine sum_le_sum fun c _ => ?_
  have h1 : ∀ φ : X → ℝ, ∑ x, D.μ x * D.ν c * φ x = D.ν c * ∑ x, D.μ x * φ x := by
    intro φ
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, h1]
  refine mul_le_mul_of_nonneg_left ?_ (D.ν_pos c).le
  rw [D.sum_class_function (fun s => ‖D.classMean (fun y => Z y c) s‖ ^ 2), D.sum_by_class]
  refine sum_le_sum fun s _ => ?_
  have hm := D.mass_pos s
  have h2 := weighted_sum_sq_le (univ.filter fun x => D.S x = s) D.μ (fun x _ => (D.μ_pos x).le)
    (fun y => Z y c)
  have h3 : ∑ x ∈ univ.filter (fun x => D.S x = s), D.μ x = D.mass s := by
    unfold mass valueMass
    exact sum_congr (by ext y; simp only [mem_filter]) fun _ _ => rfl
  have h4 : ∑ x ∈ univ.filter (fun x => D.S x = s), D.μ x • Z x c =
      D.mass s • D.classMean (fun y => Z y c) s := by
    unfold classMean
    rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
  rw [h3, h4, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq, mul_assoc] at h2
  exact le_of_mul_le_mul_left h2 hm

/-- `P_U` is a contraction on tables. -/
theorem tnorm_projectU_le (Z : X → C → E) : D.tnorm (D.project .U Z) ≤ D.tnorm Z := by
  refine le_trans ?_ (D.tnorm_classMean_le Z)
  refine price_le_of_sq_le (D.tnorm_nonneg _) ?_
  rw [tnorm_sq, tnorm_sq, sum_comm,
    sum_comm (f := fun x c => D.μ x * D.ν c * ‖D.classMean (fun y => Z y c) (D.S x)‖ ^ 2)]
  refine sum_le_sum fun c _ => ?_
  have h1 : ∀ φ : X → ℝ, ∑ x, D.μ x * D.ν c * φ x = D.ν c * ∑ x, D.μ x * φ x := by
    intro φ
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, h1]
  refine mul_le_mul_of_nonneg_left ?_ (D.ν_pos c).le
  have h2 := joint_gap_center_le D.μ D.μ_sum (fun x => D.classMean (fun y => Z y c) (D.S x))
  have h3 : ∑ x, D.μ x • D.classMean (fun y => Z y c) (D.S x) = D.mean (fun y => Z y c) := by
    show D.mean (fun x => D.classMean (fun y => Z y c) (D.S x)) = _
    rw [mean_eq_classes, mean_eq_classes]
    exact sum_congr rfl fun s _ => by rw [D.classMean_class (D.classMean fun y => Z y c)]
  rw [h3] at h2
  exact h2

/-- `P_C⁰` is a contraction on tables. -/
theorem tnorm_projectC_le (Z : X → C → E) : D.tnorm (D.project .C Z) ≤ D.tnorm Z := by
  refine price_le_of_sq_le (D.tnorm_nonneg _) ?_
  rw [tnorm_sq_rows, tnorm_sq_rows]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (D.μ_pos x).le
  rw [cnorm_sq, cnorm_sq]
  exact joint_gap_center_le D.ν D.ν_sum (Z x)

/-- `Q` is a contraction. -/
theorem tnorm_Q_le (Z : X → C → E) : D.tnorm (D.Q Z) ≤ D.tnorm Z :=
  (D.tnorm_projectU_le (D.project .C Z)).trans (D.tnorm_projectC_le Z)

/-- The size of the difference in the model is at least that in the language minus the error. -/
theorem size_ge (Y F : X → C → E) : D.tnorm (D.Q F) - D.tnorm (Y - F) ≤ D.tnorm (D.Q Y) := by
  have h1 := D.tnorm_triangle (D.Q F) (D.Q Y)
  have h2 : D.Q F - D.Q Y = D.Q (F - Y) := (D.project_sub .Q F Y).symm
  have h3 := D.tnorm_Q_le (F - Y)
  rw [h2] at h1
  rw [D.tnorm_sub_comm Y F]
  linarith

/-- The scalar product of a table with the unit direction of another one. -/
theorem direction_le {A : X → C → E} (ha : 0 < D.tnorm A) (Z : X → C → E) :
    tableInner D.μ D.ν ((D.tnorm A)⁻¹ • A) Z ≤ D.tnorm Z := by
  rw [price_tableInner_smul_left, ← div_eq_inv_mul, div_le_iff₀ ha, mul_comm]
  exact price_tableInner_le D.μ D.ν (fun x => (D.μ_pos x).le) (fun c => (D.ν_pos c).le) A Z

theorem direction_ge {A : X → C → E} (ha : 0 < D.tnorm A) (Z : X → C → E) :
    D.tnorm A - D.tnorm Z ≤ tableInner D.μ D.ν ((D.tnorm A)⁻¹ • A) (A - Z) := by
  rw [price_tableInner_sub_right]
  have h1 := D.direction_le ha Z
  have h2 : tableInner D.μ D.ν ((D.tnorm A)⁻¹ • A) A = D.tnorm A := by
    rw [price_tableInner_smul_left, price_tableInner_self D.μ D.ν (fun x => (D.μ_pos x).le)
      (fun c => (D.ν_pos c).le)]
    show (D.tnorm A)⁻¹ * D.tnorm A ^ 2 = D.tnorm A
    field_simp
    ring
  rw [h2]
  linarith

/-- The norm of a linear image of a table. -/
theorem tnorm_map_le {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F)
    (Z : X → C → E) : D.tnorm (fun x c => L (Z x c)) ≤ ‖L‖ * D.tnorm Z := by
  refine price_le_of_sq_le (mul_nonneg (norm_nonneg _) (D.tnorm_nonneg _)) ?_
  rw [mul_pow, tnorm_sq, tnorm_sq, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (Z x c)) 2
  rw [mul_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (D.μ_pos x).le (D.ν_pos c).le)
  linarith

end Norms

section Substitution
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The natural row. -/
theorem substituted_natural (Z : X → E) (x : X) : D.substituted Z (some (D.S x)) x = Z x := by
  unfold substituted residual
  abel

end Substitution
end Contrasts

namespace EventGraph
variable {n : ℕ} {V : Fin n → Type v} (G : EventGraph n V)

theorem eval_initial (u : ∀ k, V k) {k : Fin n} (h : k ∈ G.initial) : G.eval u k = u k := by
  conv_lhs => rw [eval]
  rw [if_pos h]

theorem eval_event (u : ∀ k, V k) {k : Fin n} (h : k ∉ G.initial) :
    G.eval u k = G.op k (G.eval u) := by
  conv_lhs => rw [eval]
  rw [if_neg h]
  exact G.op_local k _ _ fun j hj => dif_pos (G.parents_lt k j hj)

end EventGraph

namespace EarlyBoundary
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] {D : Contrasts X C S₀}
  {n : ℕ} {V : Fin n → Type v} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {G : EventGraph n V} (B : EarlyBoundary D G)

/-- The reading of one port from a joint state. -/
def coord (k : Fin n) : PiLp 2 V →ₗ[ℝ] V k where
  toFun z := z k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The substitution changes only the marked group of the boundary. -/
theorem substituted_other (t : Option S₀) (x : X) {k : Fin n} (hk : k ∈ B.ports) (hA : k ≠ B.A) :
    D.substituted B.state t x k = B.state x k := by
  have hmean : (D.mean B.state) k = D.mean (fun x => B.state x k) := by
    show coord k (D.mean B.state) = _
    simp only [Contrasts.mean, map_sum, map_smul]
    rfl
  have hclass : ∀ s, (D.classMean B.state s) k = D.classMean (fun x => B.state x k) s := by
    intro s
    show coord k (D.classMean B.state s) = _
    simp only [Contrasts.classMean_eq, map_sum, map_smul]
    rfl
  have hrec : ∀ t, (D.record B.state t) k = 0 := by
    intro t
    cases t with
    | none => rfl
    | some s =>
      obtain ⟨y, rfl⟩ := D.onto s
      show (D.classMean B.state (D.S y)) k - (D.mean B.state) k = 0
      rw [hclass, hmean]
      exact congrFun (B.only_A k hk hA) y
  show (D.mean B.state) k + (D.record B.state t) k +
    (B.state x k - (D.mean B.state) k - (D.record B.state (some (D.S x))) k) = B.state x k
  rw [hrec, hrec]
  abel

/-- Every event without a path from the marked group keeps its value under the substitution. -/
theorem bypass_value (t : Option S₀) (x : X) (c : C) :
    ∀ k, ¬ G.Path B.A k →
      B.continuation k c (D.substituted B.state t x) = B.continuation k c (B.state x) := by
  intro k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro hk
    unfold continuation at ih ⊢
    by_cases hi : k ∈ G.initial
    · rw [G.eval_initial _ hi, G.eval_initial _ hi]
      unfold input
      by_cases hp : k ∈ B.ports
      · rw [if_pos hp, if_pos hp]
        exact B.substituted_other t x hp fun h => hk (h ▸ Relation.ReflTransGen.refl)
      · rw [if_neg hp, if_neg hp]
    · rw [G.eval_event _ hi, G.eval_event _ hi]
      refine G.op_local k _ _ fun j hj => ih j (G.parents_lt k j hj) fun hj' => hk ?_
      exact hj'.tail ⟨hi, hj⟩

end EarlyBoundary
end
end LTIntRelease.LTInt.Ch6
