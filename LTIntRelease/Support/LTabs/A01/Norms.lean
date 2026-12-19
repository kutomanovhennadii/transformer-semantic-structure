/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A01.Spaces

namespace LTIntRelease.LTabs.A01
open Set
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E F G : Fin n → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

def maxPos (x : State E) : ℝ := ‖x‖

def asTwo (x : State E) : PiLp 2 E := (WithLp.equiv 2 (State E)).symm x

def twoPos (x : State E) : ℝ := ‖asTwo x‖

def weight (w : Fin n → ℝ) (x : State E) : State E := fun i => w i • x i

def weightedMax (w : Fin n → ℝ) (x : State E) : ℝ := maxPos (weight w x)

def weightedTwo (w : Fin n → ℝ) (x : State E) : ℝ := twoPos (weight w x)

theorem maxPos_norm (x y : State E) (a : ℝ) :
    0 ≤ maxPos x ∧ (maxPos x = 0 ↔ x = 0) ∧
    maxPos (a • x) = |a| * maxPos x ∧
    maxPos (x+y) ≤ maxPos x+maxPos y := by
  refine ⟨norm_nonneg _,norm_eq_zero,?_,norm_add_le _ _⟩
  simp [maxPos,norm_smul,Real.norm_eq_abs]

theorem twoPos_formula (x : State E) :
    twoPos x = Real.sqrt (∑ i : Fin n, ‖x i‖^2) := by
  rw [twoPos,PiLp.norm_eq_of_L2]
  rfl

theorem asTwo_add (x y : State E) : asTwo (x+y) = asTwo x + asTwo y := rfl
theorem asTwo_smul (a : ℝ) (x : State E) : asTwo (a • x) = a • asTwo x := rfl

theorem twoPos_norm (x y : State E) (a : ℝ) :
    0 ≤ twoPos x ∧ (twoPos x = 0 ↔ x = 0) ∧
    twoPos (a • x) = |a| * twoPos x ∧
    twoPos (x+y) ≤ twoPos x+twoPos y := by
  refine ⟨norm_nonneg _,?_,?_,?_⟩
  · rw [twoPos,norm_eq_zero]
    constructor
    · intro h
      exact (WithLp.equiv 2 (State E)).symm.injective h
    · intro h
      subst x
      rfl
  · simp [twoPos,asTwo_smul,norm_smul,Real.norm_eq_abs]
  · simpa [twoPos,asTwo_add] using norm_add_le (asTwo x) (asTwo y)

theorem max_le_two (x : State E) : maxPos x ≤ twoPos x := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (asTwo x))).2
  intro i
  change ‖x i‖ ≤ twoPos x
  rw [twoPos_formula]
  have hn : 0 ≤ ∑ j : Fin n, ‖x j‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsingle : ‖x i‖^2 ≤ ∑ j : Fin n, ‖x j‖^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt hn,Real.sqrt_nonneg (∑ j : Fin n, ‖x j‖^2),norm_nonneg (x i)]

theorem two_le_sqrt_n_max (x : State E) :
    twoPos x ≤ Real.sqrt (n:ℝ)*maxPos x := by
  rw [twoPos_formula,maxPos]
  have hsum : (∑ j : Fin n, ‖x j‖^2) ≤ (n:ℝ)*‖x‖^2 := by
    calc
      (∑ j : Fin n, ‖x j‖^2) ≤ ∑ _j : Fin n, ‖x‖^2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := norm_le_pi_norm x j
        nlinarith [norm_nonneg (x j),norm_nonneg x]
      _ = _ := by simp
  have hn : 0 ≤ ∑ j : Fin n, ‖x j‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnr : 0 ≤ (n:ℝ) := by positivity
  have hs : Real.sqrt (∑ j : Fin n, ‖x j‖^2) ≤ Real.sqrt ((n:ℝ)*‖x‖^2) :=
    Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul hnr,Real.sqrt_sq (norm_nonneg x)] at hs
  exact hs

@[simp] theorem weight_add (w : Fin n → ℝ) (x y : State E) :
    weight w (x+y) = weight w x + weight w y := by
  funext i
  simp [weight,smul_add]

@[simp] theorem weight_smul (w : Fin n → ℝ) (a : ℝ) (x : State E) :
    weight w (a • x) = a • weight w x := by
  funext i
  simp [weight,smul_smul,mul_comm]

theorem weight_injective (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    Function.Injective (weight (E := E) w) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change w i • x i = w i • y i at hi
  exact (smul_right_injective (E i) (ne_of_gt (hw i))) hi

theorem weightedMax_norm (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (x y : State E) (a : ℝ) :
    0 ≤ weightedMax w x ∧ (weightedMax w x = 0 ↔ x = 0) ∧
    weightedMax w (a • x) = |a| * weightedMax w x ∧
    weightedMax w (x+y) ≤ weightedMax w x+weightedMax w y := by
  rcases maxPos_norm (weight w x) (weight w y) a with ⟨hn,hz,hs,ha⟩
  refine ⟨hn,?_,?_,?_⟩
  · rw [weightedMax,hz]
    constructor
    · intro h
      apply weight_injective w hw
      rw [h]
      funext i
      change (0 : State E) i = w i • (0 : State E) i
      simp
    · intro h
      subst h
      funext i
      change w i • (0 : State E) i = (0 : State E) i
      simp
  · simpa [weightedMax,weight_smul] using hs
  · simpa [weightedMax,weight_add] using ha

theorem weightedTwo_norm (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (x y : State E) (a : ℝ) :
    0 ≤ weightedTwo w x ∧ (weightedTwo w x = 0 ↔ x = 0) ∧
    weightedTwo w (a • x) = |a| * weightedTwo w x ∧
    weightedTwo w (x+y) ≤ weightedTwo w x+weightedTwo w y := by
  rcases twoPos_norm (weight w x) (weight w y) a with ⟨hn,hz,hs,ha⟩
  refine ⟨hn,?_,?_,?_⟩
  · rw [weightedTwo,hz]
    constructor
    · intro h
      apply weight_injective w hw
      rw [h]
      funext i
      change (0 : State E) i = w i • (0 : State E) i
      simp
    · intro h
      subst h
      funext i
      change w i • (0 : State E) i = (0 : State E) i
      simp
  · simpa [weightedTwo,weight_smul] using hs
  · simpa [weightedTwo,weight_add] using ha

theorem weighted_two_comparison (w : Fin n → ℝ) (x : State E) :
    weightedMax w x ≤ weightedTwo w x ∧
      weightedTwo w x ≤ Real.sqrt (n:ℝ)*weightedMax w x :=
  ⟨max_le_two _,two_le_sqrt_n_max _⟩

theorem weighted_comparison (w : Fin n → ℝ) (x : State E)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ i, a ≤ w i ∧ w i ≤ b) :
    a*maxPos x ≤ weightedMax w x ∧ weightedMax w x ≤ b*maxPos x := by
  constructor
  · have h : ‖x‖ ≤ ‖weight w x‖/a := by
      apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) ha.le)).2
      intro i
      apply (le_div_iff₀ ha).2
      calc
        ‖x i‖*a ≤ w i*‖x i‖ := by
          simpa [mul_comm] using mul_le_mul_of_nonneg_right (hw i).1 (norm_nonneg (x i))
        _ = ‖weight w x i‖ := by
          simp [weight,norm_smul,Real.norm_eq_abs,abs_of_pos (ha.trans_le (hw i).1)]
        _ ≤ ‖weight w x‖ := norm_le_pi_norm _ i
    simpa [maxPos,weightedMax,mul_comm] using (le_div_iff₀ ha).1 h
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hb (norm_nonneg x))).2
    intro i
    rw [show weight w x i = w i • x i from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (ha.trans_le (hw i).1)]
    exact mul_le_mul (hw i).2 (norm_le_pi_norm _ _) (norm_nonneg _) hb

/-- Explicit conversion maps transport a linear operator between normed models. -/
theorem norm_change_bound {X X' Y Y' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (T : X →L[ℝ] Y) (I : X' →L[ℝ] X) (O : Y →L[ℝ] Y')
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hI : ∀ x, a*‖I x‖ ≤ ‖x‖) (hO : ∀ y, ‖O y‖ ≤ b*‖y‖) :
    ‖O.comp (T.comp I)‖ ≤ b/a*‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hi : ‖I x‖ ≤ ‖x‖/a := (le_div_iff₀ ha).2 (by simpa [mul_comm] using hI x)
  calc
    ‖(O.comp (T.comp I)) x‖ ≤ b*‖T (I x)‖ := hO _
    _ ≤ b*(‖T‖*‖I x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) hb
    _ ≤ b*(‖T‖*(‖x‖/a)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hi (norm_nonneg T)) hb
    _ = b/a*‖T‖*‖x‖ := by ring

section Blocks

def tokenNorms (x : State E) : Fin n → ℝ := fun i => ‖x i‖

def blockNormMatrix (T : State E →L[ℝ] State F) : Fin n → Fin n → ℝ :=
  fun i j => ‖block T i j‖

theorem blockNorm_nonneg (T : State E →L[ℝ] State F) (i j : Fin n) :
    0 ≤ blockNormMatrix T i j := norm_nonneg _

theorem blockNorm_apply_bound (T : State E →L[ℝ] State F) (x : State E) (i : Fin n) :
    ‖T x i‖ ≤ ∑ j : Fin n, blockNormMatrix T i j * ‖x j‖ := by
  rw [block_apply_sum T]
  calc
    ‖∑ j : Fin n, block T i j (x j)‖ ≤ ∑ j : Fin n, ‖block T i j (x j)‖ :=
      norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => (block T i j).le_opNorm (x j)

theorem blockNorm_comp_bound (S : State F →L[ℝ] State G)
    (T : State E →L[ℝ] State F) (i j : Fin n) :
    blockNormMatrix (S.comp T) i j ≤
      ∑ k : Fin n, blockNormMatrix S i k * blockNormMatrix T k j := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [block_comp S T,Finset.sum_mul]
  calc
    ‖∑ k : Fin n, block S i k (block T k j v)‖ ≤
      ∑ k : Fin n, ‖block S i k (block T k j v)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      calc
        ‖block S i k (block T k j v)‖ ≤
          ‖block S i k‖*‖block T k j v‖ := (block S i k).le_opNorm _
        _ ≤ ‖block S i k‖*(‖block T k j‖*‖v‖) :=
          mul_le_mul_of_nonneg_left ((block T k j).le_opNorm v) (norm_nonneg _)
        _ = _ := by simp [blockNormMatrix,mul_assoc]

theorem max_row_bound (T : State E →L[ℝ] State F) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i, (∑ j : Fin n, blockNormMatrix T i j) ≤ M) :
    ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg x))).2
  intro i
  calc
    ‖T x i‖ ≤ ∑ j : Fin n, blockNormMatrix T i j*‖x j‖ :=
      blockNorm_apply_bound T x i
    _ ≤ ∑ j : Fin n, blockNormMatrix T i j*‖x‖ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (norm_le_pi_norm x j) (blockNorm_nonneg T i j)
    _ = (∑ j : Fin n, blockNormMatrix T i j)*‖x‖ := by rw [Finset.sum_mul]
    _ ≤ M*‖x‖ := mul_le_mul_of_nonneg_right (h i) (norm_nonneg x)

theorem blockNorm_causal (T : State E →L[ℝ] State F)
    (h : ∀ i j, i < j → block T i j = 0) (i j : Fin n) (hij : i < j) :
    blockNormMatrix T i j = 0 := by simp [blockNormMatrix,h i j hij]

end Blocks
section AdditionalNorms

theorem lipschitz_norm_change {X X' Y Y' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (f : X → Y) (I : X' →L[ℝ] X) (O : Y →L[ℝ] Y')
    (U : Set X) (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hI : ∀ x, a*‖I x‖ ≤ ‖x‖) (hO : ∀ y, ‖O y‖ ≤ b*‖y‖)
    (hf : ∀ x y, x ∈ U → y ∈ U → ‖f x-f y‖ ≤ c*‖x-y‖)
    (x y : X') (hx : I x ∈ U) (hy : I y ∈ U) :
    ‖O (f (I x))-O (f (I y))‖ ≤ b/a*c*‖x-y‖ := by
  have hi : ‖I (x-y)‖ ≤ ‖x-y‖/a :=
    (le_div_iff₀ ha).2 (by simpa [mul_comm] using hI (x-y))
  rw [← map_sub]
  calc
    _ ≤ b*‖f (I x)-f (I y)‖ := hO _
    _ ≤ b*(c*‖I x-I y‖) := mul_le_mul_of_nonneg_left (hf _ _ hx hy) hb
    _ ≤ b*(c*(‖x-y‖/a)) := by
      rw [← map_sub]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hc) hb
    _ = _ := by ring

theorem weighted_row_bound (T : State E →L[ℝ] State F)
    (w w' : Fin n → ℝ) (hw : ∀ j, 0 < w j) (hw' : ∀ i, 0 < w' i)
    (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i, w' i * (∑ j : Fin n, blockNormMatrix T i j / w j) ≤ R)
    (x : State E) :
    weightedMax w' (T x) ≤ R*weightedMax w x := by
  have hpos : 0 ≤ weightedMax w x := norm_nonneg _
  have hx : ∀ j, ‖x j‖ ≤ weightedMax w x / w j := by
    intro j
    apply (le_div_iff₀ (hw j)).2
    have hj := norm_le_pi_norm (weight w x) j
    simpa [weightedMax,maxPos,weight,norm_smul,Real.norm_eq_abs,abs_of_pos (hw j),mul_comm] using hj
  change ‖weight w' (T x)‖ ≤ R*weightedMax w x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hR hpos)).2
  intro i
  rw [show weight w' (T x) i = w' i • T x i from rfl,
    norm_smul,Real.norm_eq_abs,abs_of_pos (hw' i)]
  calc
    w' i*‖T x i‖ ≤ w' i*(∑ j : Fin n, blockNormMatrix T i j*‖x j‖) :=
      mul_le_mul_of_nonneg_left (blockNorm_apply_bound T x i) (hw' i).le
    _ ≤ w' i*(∑ j : Fin n, blockNormMatrix T i j*(weightedMax w x/w j)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hx j) (blockNorm_nonneg T i j)) (hw' i).le
    _ = (w' i*(∑ j : Fin n, blockNormMatrix T i j/w j))*weightedMax w x := by
      rw [mul_assoc,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ R*weightedMax w x := mul_le_mul_of_nonneg_right (h i) hpos

def matrixCLM (M : Fin n → Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin n, M i j • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)

@[simp] theorem matrixCLM_apply (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    matrixCLM M x i = ∑ j : Fin n, M i j*x j := by
  simp [matrixCLM,ContinuousLinearMap.sum_apply]

def toTwoCLM (T : State E →L[ℝ] State F) : PiLp 2 E →L[ℝ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2) (β := F)).symm.toContinuousLinearMap.comp
    (T.comp (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2) (β := E)).toContinuousLinearMap)

def matrixTwo (M : Fin n → Fin n → ℝ) :
    PiLp 2 (fun _ : Fin n => ℝ) →L[ℝ] PiLp 2 (fun _ : Fin n => ℝ) :=
  toTwoCLM (matrixCLM M)

theorem toTwoCLM_apply (T : State E →L[ℝ] State F) (x : State E) :
    toTwoCLM T (asTwo x) = asTwo (T x) := by
  rfl

theorem twoPos_mono_nonneg (u v : Fin n → ℝ)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) : twoPos u ≤ twoPos v := by
  rw [twoPos_formula,twoPos_formula]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hu i),abs_of_nonneg ((hu i).trans (h i))]
  nlinarith [hu i,h i]

theorem twoPos_tokenNorms (x : State E) :
    twoPos (tokenNorms x) = twoPos x := by
  rw [twoPos_formula,twoPos_formula]
  simp [tokenNorms,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem two_matrix_pointwise (T : State E →L[ℝ] State F) (x : State E) :
    twoPos (T x) ≤ ‖matrixTwo (blockNormMatrix T)‖*twoPos x := by
  let M := blockNormMatrix T
  let u := tokenNorms x
  calc
    twoPos (T x) = twoPos (tokenNorms (T x)) := (twoPos_tokenNorms _).symm
    _ ≤ twoPos (matrixCLM M u) := by
      apply twoPos_mono_nonneg _ _ (fun i => norm_nonneg _)
      intro i
      simpa [M,u,tokenNorms] using blockNorm_apply_bound T x i
    _ ≤ ‖matrixTwo M‖*twoPos x := by
      rw [← twoPos_tokenNorms x]
      change ‖asTwo (matrixCLM M u)‖ ≤ ‖matrixTwo M‖*‖asTwo u‖
      rw [← toTwoCLM_apply (matrixCLM M)]
      exact (matrixTwo M).le_opNorm _

theorem two_matrix_bound (T : State E →L[ℝ] State F) :
    ‖toTwoCLM T‖ ≤ ‖matrixTwo (blockNormMatrix T)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let v := (WithLp.equiv 2 (State E)) x
  have hx : asTwo v = x := (WithLp.equiv 2 (State E)).symm_apply_apply x
  have hb := two_matrix_pointwise T v
  change ‖asTwo (T v)‖ ≤ ‖matrixTwo (blockNormMatrix T)‖*‖asTwo v‖ at hb
  rwa [← toTwoCLM_apply T,hx] at hb

end AdditionalNorms

end
end LTIntRelease.LTabs.A01
