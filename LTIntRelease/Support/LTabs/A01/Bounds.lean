/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A01.Transfer

namespace LTIntRelease.LTabs.A01
open Set
open scoped BigOperators Topology
noncomputable section

section Majorants
variable {n : ℕ} {E : ℕ → Fin n → Type*}
variable [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]

def majorantStep (M : Fin n → Fin n → ℝ) (u b : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (∑ j : Fin n, M i j*u j)+b i

def majorantRun (M : ℕ → Fin n → Fin n → ℝ) (b : ℕ → Fin n → ℝ)
    (u : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => u
  | l+1 => majorantStep (M l) (majorantRun M b u l) (b l)

theorem majorantStep_mono (M : Fin n → Fin n → ℝ)
    (u v b c : Fin n → ℝ) (hm : ∀ i j, 0 ≤ M i j)
    (hu : ∀ j, u j ≤ v j) (hb : ∀ i, b i ≤ c i) :
    ∀ i, majorantStep M u b i ≤ majorantStep M v c i := by
  intro i
  apply add_le_add _ (hb i)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (hm i j)

theorem forced_majorant
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1)))
    (r : (l : ℕ) → State (E (l+1))) (e : State (E 0))
    (M : ℕ → Fin n → Fin n → ℝ) (b : ℕ → Fin n → ℝ)
    (u : Fin n → ℝ)
    (hM : ∀ l i j, blockNormMatrix (B l) i j ≤ M l i j)
    (hb : ∀ l i, ‖r l i‖ ≤ b l i) (hu : ∀ i, ‖e i‖ ≤ u i)
    (L : ℕ) : ∀ i, ‖forcedRun B r e L i‖ ≤ majorantRun M b u L i := by
  have hm : ∀ l i j, 0 ≤ M l i j :=
    fun l i j => (blockNorm_nonneg (B l) i j).trans (hM l i j)
  induction L with
  | zero => exact hu
  | succ l ih =>
    intro i
    change ‖B l (forcedRun B r e l) i + r l i‖ ≤
      majorantStep (M l) (majorantRun M b u l) (b l) i
    calc
      _ ≤ ‖B l (forcedRun B r e l) i‖ + ‖r l i‖ := norm_add_le _ _
      _ ≤ (∑ j : Fin n, blockNormMatrix (B l) i j*‖forcedRun B r e l j‖) + b l i :=
        add_le_add (blockNorm_apply_bound (B l) (forcedRun B r e l) i) (hb l i)
      _ ≤ _ := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro j _
        exact (mul_le_mul_of_nonneg_right (hM l i j) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (ih j) (hm l i j))

theorem source_prefix_zero
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1)))
    (r : (l : ℕ) → State (E (l+1))) (e : State (E 0)) (j : Fin n)
    (hB : ∀ l i k, i < k → block (B l) i k = 0)
    (h0 : ∀ i < j, e i = 0) (hr : ∀ l i, i < j → r l i = 0)
    (L : ℕ) : ∀ i < j, forcedRun B r e L i = 0 := by
  induction L with
  | zero => exact h0
  | succ l ih =>
    intro i hi
    change B l (forcedRun B r e l) i + r l i = 0
    rw [hr l i hi,add_zero,block_apply_sum (B l)]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < j
    · rw [ih k hk,map_zero]
    · have hik : i < k := hi.trans_le (le_of_not_gt hk)
      rw [hB l i k hik]
      rfl
end Majorants

section Scalar
variable {X : ℕ → Type*}
variable [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]

def scalarEnvelope (a b : ℕ → ℝ) (u : ℝ) : ℕ → ℝ
  | 0 => u
  | l+1 => a l*scalarEnvelope a b u l+b l

theorem scalar_majorant (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (e : X 0) (a b : ℕ → ℝ) (u : ℝ)
    (ha : ∀ l, ‖B l‖ ≤ a l) (hb : ∀ l, ‖r l‖ ≤ b l) (hu : ‖e‖ ≤ u) :
    ∀ L, ‖forcedRun B r e L‖ ≤ scalarEnvelope a b u L := by
  intro L
  induction L with
  | zero => exact hu
  | succ l ih =>
    change ‖B l (forcedRun B r e l)+r l‖ ≤ a l*scalarEnvelope a b u l+b l
    have han : 0 ≤ a l := (norm_nonneg _).trans (ha l)
    calc
      _ ≤ ‖B l (forcedRun B r e l)‖+‖r l‖ := norm_add_le _ _
      _ ≤ ‖B l‖*‖forcedRun B r e l‖+b l := add_le_add ((B l).le_opNorm _) (hb l)
      _ ≤ _ := add_le_add_right (mul_le_mul (ha l) ih (norm_nonneg _) han) _

theorem contraction_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y) (q : ℝ) (hq : ‖B‖ ≤ q) (hlt : q < 1) (v : X) (hv : v ≠ 0) :
    ‖B v‖ < ‖v‖ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc
    ‖B v‖ ≤ ‖B‖*‖v‖ := B.le_opNorm v
    _ ≤ q*‖v‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    _ < 1*‖v‖ := mul_lt_mul_of_pos_right hlt hpos
    _ = ‖v‖ := one_mul _

theorem exists_amplified_direction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y) (h : 1 < ‖B‖) : ∃ v, ‖v‖ < ‖B v‖ := by
  by_contra! hh
  have he : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound B (by norm_num)
    (fun v => by simpa using hh v)
  linarith

theorem all_direction_amplification {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : X →L[ℝ] Y) (c : ℝ) (hc : 1 < c)
    (h : ∀ v, c*‖v‖ ≤ ‖B v‖) (v : X) (hv : v ≠ 0) : ‖v‖ < ‖B v‖ := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  calc
    ‖v‖ = 1*‖v‖ := by ring
    _ < c*‖v‖ := mul_lt_mul_of_pos_right hc hp
    _ ≤ ‖B v‖ := h v
end Scalar

section Uniform
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem compact_derivative_bound (F : X → Y) (U K : Set X)
    (ho : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U) :
    ∃ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ F y‖ ≤ ‖fderiv ℝ F x‖ := by
  have hd : ContinuousOn (fun x => ‖fderiv ℝ F x‖) K :=
    ((hF.fderiv_of_isOpen ho (m := 0) (by norm_num)).continuousOn.mono hKU).norm
  exact hK.exists_isMaxOn hne hd

theorem segment_bound (F : X → Y) (U K : Set X)
    (ho : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (x h : X) (hKU : K ⊆ U)
    (hs : MapsTo (segment x h) (Icc (0:ℝ) 1) K)
    (M : ℝ) (hM : ∀ z ∈ K, ‖fderiv ℝ F z‖ ≤ M) :
    ‖F (x+h)-F x‖ ≤ M*‖h‖ :=
  exact_increment_norm_le F U ho hF x h (fun _ ht => hKU (hs ht)) M
    (fun _ ht => hM _ (hs ht))

theorem convex_bound (F : X → Y) (U K : Set X)
    (ho : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hKU : K ⊆ U) (hconv : Convex ℝ K)
    (M : ℝ) (hM : ∀ z ∈ K, ‖fderiv ℝ F z‖ ≤ M)
    (x y : X) (hx : x ∈ K) (hy : y ∈ K) :
    ‖F y-F x‖ ≤ M*‖y-x‖ := by
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hF.contDiffAt (ho.mem_nhds (hKU hz))).differentiableAt (by norm_num))
    hM hconv hx hy

theorem finite_family_bound {I : Type*} [Fintype I] (M : I → ℝ) :
    ∃ C : ℝ, ∀ i, M i ≤ C := by
  classical
  refine ⟨∑ j : I, max (M j) 0,?_⟩
  intro i
  exact (le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_right (M j) 0) (Finset.mem_univ i))
end Uniform
section IntegralBlocks
open MeasureTheory
open scoped Interval
variable {n : ℕ} {E F : Fin n → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, CompleteSpace (F i)]

def blockProjectionCLM (i j : Fin n) :
    (State E →L[ℝ] State F) →L[ℝ] (E j →L[ℝ] F i) :=
  ((ContinuousLinearMap.compL ℝ (E j) (State E) (F i)).flip (injectCoord j)).comp
    (ContinuousLinearMap.compL ℝ (State E) (State F) (F i) (coord i))

theorem blockProjectionCLM_apply (i j : Fin n) (T : State E →L[ℝ] State F) :
    blockProjectionCLM i j T = block T i j := by
  ext v
  rfl

theorem integrated_block_bound (D : ℝ → State E →L[ℝ] State F)
    (hD : ContinuousOn D unitInterval) (i j : Fin n) :
    blockNormMatrix (∫ t in (0:ℝ)..1, D t) i j ≤
      ∫ t in (0:ℝ)..1, blockNormMatrix (D t) i j := by
  change ‖block (∫ t in (0:ℝ)..1,D t) i j‖ ≤ _
  rw [← blockProjectionCLM_apply,interval_apply_linear _ _ hD]
  simpa only [blockNormMatrix,blockProjectionCLM_apply] using
    (intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => blockProjectionCLM i j (D t)) (by norm_num : (0:ℝ) ≤ 1))
end IntegralBlocks

section MatrixExpansion
variable {n : ℕ}

def matrixMul (A B : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => ∑ k : Fin n, A i k*B k j

def matrixIdentity : Fin n → Fin n → ℝ := fun i j => if i=j then 1 else 0

def matrixProduct (M : ℕ → Fin n → Fin n → ℝ) (a : ℕ) :
    ℕ → Fin n → Fin n → ℝ
  | 0 => matrixIdentity
  | k+1 => matrixMul (M (a+k)) (matrixProduct M a k)

theorem matrixCLM_mul (A B : Fin n → Fin n → ℝ) :
    matrixCLM (matrixMul A B) = (matrixCLM A).comp (matrixCLM B) := by
  ext x i
  simp only [matrixCLM_apply,ContinuousLinearMap.comp_apply,matrixMul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem matrixCLM_id :
    matrixCLM (matrixIdentity (n := n)) = ContinuousLinearMap.id ℝ _ := by
  ext x i
  simp [matrixCLM_apply,matrixIdentity]

theorem matrixProduct_propagate (M : ℕ → Fin n → Fin n → ℝ) (a k : ℕ) :
    matrixCLM (matrixProduct M a k) =
      propagate (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) a k := by
  induction k with
  | zero => exact matrixCLM_id
  | succ k ih => simp only [matrixProduct,matrixCLM_mul,ih,propagate]

theorem majorant_eq_forced (M : ℕ → Fin n → Fin n → ℝ)
    (b : ℕ → Fin n → ℝ) (u : Fin n → ℝ) (L : ℕ) :
    majorantRun M b u L =
      forcedRun (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b u L := by
  induction L with
  | zero => rfl
  | succ l ih =>
    funext i
    simp [majorantRun,majorantStep,forcedRun,ih,matrixCLM_apply]

theorem majorant_source_product (M : ℕ → Fin n → Fin n → ℝ)
    (b : ℕ → Fin n → ℝ) (L : ℕ) (j : Fin L) :
    sourceAt (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b L j =
      matrixCLM (matrixProduct M (j.val+1) (L-(j.val+1))) (b j.val) := by
  have hL : j.val+1+(L-(j.val+1))=L := Nat.add_sub_of_le j.isLt
  have h := sourceAt_transport (X:=fun _ => Fin n → ℝ) (fun l => matrixCLM (M l))
    b j.val (L-(j.val+1))
  rw [← matrixProduct_propagate] at h
  -- Transport the position index along hL; simp cannot rewrite the length of Fin.
  have key : ∀ m (hm : m = L) (i : Fin m),
      sourceAt (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b m i =
        sourceAt (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b L (Fin.cast hm i) := by
    intro m hm i
    subst hm
    rfl
  calc sourceAt (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b L j
      = sourceAt (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b L
          (Fin.cast hL ⟨j.val, by omega⟩) := rfl
    _ = sourceAt (X := fun _ => Fin n → ℝ) (fun l => matrixCLM (M l)) b
          (j.val+1+(L-(j.val+1))) ⟨j.val, by omega⟩ := (key _ hL _).symm
    _ = _ := h

theorem majorant_formula (M : ℕ → Fin n → Fin n → ℝ)
    (b : ℕ → Fin n → ℝ) (u : Fin n → ℝ) (L : ℕ) :
    majorantRun M b u L =
      matrixCLM (matrixProduct M 0 L) u +
      ∑ j : Fin L, matrixCLM (matrixProduct M (j.val+1) (L-(j.val+1))) (b j.val) := by
  rw [majorant_eq_forced,forcedRun_formula_fin]
  congr 1
  · have he : ∀ l, linProp (X:=fun _ => Fin n → ℝ) (fun k => matrixCLM (M k)) l =
        matrixCLM (matrixProduct M 0 l) := by
      intro l
      induction l with
      | zero => exact matrixCLM_id.symm
      | succ l ih => simp [linProp_succ,matrixProduct,matrixCLM_mul,ih]
    rw [he]
  · apply Finset.sum_congr rfl
    intro j _
    exact majorant_source_product M b L j
end MatrixExpansion

section ScalarExpansion
def scalarCLM (a : ℝ) : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ

theorem scalar_propagate_product (a : ℕ → ℝ) (s k : ℕ) (x : ℝ) :
    propagate (X:=fun _ => ℝ) (fun l => scalarCLM (a l)) s k x =
      (∏ l ∈ Finset.range k, a (s+l))*x := by
  induction k with
  | zero => simp [propagate]
  | succ k ih =>
    simp only [propagate,ContinuousLinearMap.comp_apply,ih]
    simp only [scalarCLM,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
      Finset.prod_range_succ]
    ring

theorem scalarEnvelope_eq_forced (a b : ℕ → ℝ) (u : ℝ) (L : ℕ) :
    scalarEnvelope a b u L = forcedRun (X:=fun _ => ℝ) (fun l => scalarCLM (a l)) b u L := by
  induction L with
  | zero => rfl
  | succ l ih => simp [scalarEnvelope,forcedRun,ih,scalarCLM]

theorem scalar_majorant_formula (a b : ℕ → ℝ) (u : ℝ) (L : ℕ) :
    scalarEnvelope a b u L = (∏ k ∈ Finset.range L,a k)*u +
      ∑ j : Fin L, (∏ k ∈ Finset.range (L-(j.val+1)),a (j.val+1+k))*b j.val := by
  rw [scalarEnvelope_eq_forced,forcedRun_formula_fin]
  congr 1
  · induction L with
    | zero => simp [linProp]
    | succ l ih =>
      simp only [linProp_succ,ContinuousLinearMap.comp_apply,ih]
      simp only [scalarCLM,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
        smul_eq_mul,Finset.prod_range_succ]
      ring
  · apply Finset.sum_congr rfl
    intro j _
    have hL : j.val+1+(L-(j.val+1))=L := Nat.add_sub_of_le j.isLt
    have hh := sourceAt_transport (X:=fun _ => ℝ) (fun l => scalarCLM (a l))
      b j.val (L-(j.val+1))
    rw [scalar_propagate_product] at hh
    -- Transport the position index along hL; simp cannot rewrite the length of Fin.
    have key : ∀ m (hm : m = L) (i : Fin m),
        sourceAt (X := fun _ => ℝ) (fun l => scalarCLM (a l)) b m i =
          sourceAt (X := fun _ => ℝ) (fun l => scalarCLM (a l)) b L (Fin.cast hm i) := by
      intro m hm i
      subst hm
      rfl
    calc sourceAt (X := fun _ => ℝ) (fun l => scalarCLM (a l)) b L j
        = sourceAt (X := fun _ => ℝ) (fun l => scalarCLM (a l)) b L
            (Fin.cast hL ⟨j.val, by omega⟩) := rfl
      _ = sourceAt (X := fun _ => ℝ) (fun l => scalarCLM (a l)) b
            (j.val+1+(L-(j.val+1))) ⟨j.val, by omega⟩ := (key _ hL _).symm
      _ = _ := hh
end ScalarExpansion

section PathBounds
open MeasureTheory
open scoped Interval
variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def pathLength (d : ℕ → ℝ → X) (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.range L, ∫ t in (0:ℝ)..1, ‖d l t‖

theorem path_length_bound (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (γ d : ℕ → ℝ → X) (p : ℕ → X) (L : ℕ) (M : ℝ)
    (h0 : ∀ l < L, γ l 0 = p l) (h1 : ∀ l < L, γ l 1 = p (l+1))
    (hg : ∀ l < L, ∀ t ∈ unitInterval, HasDerivAt (γ l) (d l t) t)
    (hd : ∀ l < L, ContinuousOn (d l) unitInterval)
    (hU : ∀ l < L, MapsTo (γ l) unitInterval U)
    (hM : ∀ l < L, ∀ t ∈ unitInterval, ‖fderiv ℝ f (γ l t)‖ ≤ M) :
    ‖f (p L)-f (p 0)‖ ≤ M*pathLength d L := by
  rw [piecewise_path_increment f U ho hf γ d p L h0 h1 hg hd hU,pathLength,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro l hl
  have hl' := Finset.mem_range.mp hl
  have hD := path_derivative_continuous f U ho hf (γ l) (d l) (hg l hl') (hd l hl') (hU l hl')
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ‖fderiv ℝ f (γ l t) (d l t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0:ℝ)..1, M*‖d l t‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (hD.norm.intervalIntegrable_of_Icc (by norm_num))
        ((continuousOn_const.mul (hd l hl').norm).intervalIntegrable_of_Icc (by norm_num))
      intro t ht
      exact ((fderiv ℝ f (γ l t)).le_opNorm (d l t)).trans
        (mul_le_mul_of_nonneg_right (hM l hl' t ht) (norm_nonneg _))
    _ = M*(∫ t in (0:ℝ)..1, ‖d l t‖) := intervalIntegral.integral_const_mul _ _

theorem contraction_segment (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x h : X)
    (hs : MapsTo (segment x h) unitInterval U) (q : ℝ) (hq : q < 1)
    (hM : ∀ t ∈ unitInterval, ‖fderiv ℝ f (segment x h t)‖ ≤ q)
    (hh : h ≠ 0) : ‖f (x+h)-f x‖ < ‖h‖ := by
  exact (exact_increment_norm_le f U ho hf x h hs q hM).trans_lt
    (by simpa using mul_lt_mul_of_pos_right hq (norm_pos_iff.mpr hh))

theorem finite_family_max {I : Type*} [Fintype I] [Nonempty I] (M : I → ℝ) :
    ∃ i : I, ∀ j, M j ≤ M i := by
  classical
  have hne : (Finset.univ.image M).Nonempty := Finset.univ_nonempty.image _
  let C := (Finset.univ.image M).max' hne
  have hmem : C ∈ Finset.univ.image M := Finset.max'_mem _ _
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hmem
  refine ⟨i,?_⟩
  intro j
  rw [he]
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
end PathBounds

section CompactFamily
variable {I : Type*} [Fintype I] {X Y : I → Type*}
variable [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
variable [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
variable [∀ i, CompleteSpace (Y i)]

theorem finite_compact_family_bound
    (f : (i : I) → X i → Y i) (U K : (i : I) → Set (X i))
    (ho : ∀ i, IsOpen (U i)) (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i))
    (hk : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty)
    (hKU : ∀ i, K i ⊆ U i) :
    ∃ C : ℝ, ∀ i x, x ∈ K i → ‖fderiv ℝ (f i) x‖ ≤ C := by
  classical
  have hh : ∀ i, ∃ x ∈ K i, ∀ y ∈ K i, ‖fderiv ℝ (f i) y‖ ≤ ‖fderiv ℝ (f i) x‖ :=
    fun i => compact_derivative_bound (f i) (U i) (K i) (ho i) (hf i) (hk i) (hne i) (hKU i)
  choose z hz hmax using hh
  obtain ⟨C,hC⟩ := finite_family_bound (fun i => ‖fderiv ℝ (f i) (z i)‖)
  exact ⟨C,fun i x hx => (hmax i x hx).trans (hC i)⟩
end CompactFamily

section MajorizedComposition
variable {n : ℕ} {E F G : Fin n → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

theorem blockNorm_comp_majorized (S : State F →L[ℝ] State G)
    (T : State E →L[ℝ] State F) (A B : Fin n → Fin n → ℝ)
    (hA : ∀ i j, blockNormMatrix S i j ≤ A i j)
    (hB : ∀ i j, blockNormMatrix T i j ≤ B i j) (i j : Fin n) :
    blockNormMatrix (S.comp T) i j ≤ matrixMul A B i j := by
  refine (blockNorm_comp_bound S T i j).trans ?_
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul (hA i k) (hB k j) (blockNorm_nonneg T k j)
    ((blockNorm_nonneg S i k).trans (hA i k))
end MajorizedComposition

section ExpandedBounds
variable {n : ℕ} {E : ℕ → Fin n → Type*}
variable [∀ l i, NormedAddCommGroup (E l i)] [∀ l i, NormedSpace ℝ (E l i)]

theorem forced_majorant_expanded
    (B : (l : ℕ) → State (E l) →L[ℝ] State (E (l+1)))
    (r : (l : ℕ) → State (E (l+1))) (e : State (E 0))
    (M : ℕ → Fin n → Fin n → ℝ) (b : ℕ → Fin n → ℝ)
    (u : Fin n → ℝ) (hM : ∀ l i j, blockNormMatrix (B l) i j ≤ M l i j)
    (hb : ∀ l i, ‖r l i‖ ≤ b l i) (hu : ∀ i, ‖e i‖ ≤ u i)
    (L : ℕ) (i : Fin n) :
    ‖forcedRun B r e L i‖ ≤
      (matrixCLM (matrixProduct M 0 L) u +
        ∑ j : Fin L, matrixCLM (matrixProduct M (j.val+1) (L-(j.val+1))) (b j.val)) i := by
  rw [← majorant_formula M b u L]
  exact forced_majorant B r e M b u hM hb hu L i

theorem scalar_majorant_expanded {X : ℕ → Type*}
    [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
    (B : (l : ℕ) → X l →L[ℝ] X (l+1))
    (r : (l : ℕ) → X (l+1)) (e : X 0) (a b : ℕ → ℝ) (u : ℝ)
    (ha : ∀ l, ‖B l‖ ≤ a l) (hb : ∀ l, ‖r l‖ ≤ b l) (hu : ‖e‖ ≤ u)
    (L : ℕ) :
    ‖forcedRun B r e L‖ ≤ (∏ k ∈ Finset.range L,a k)*u +
      ∑ j : Fin L, (∏ k ∈ Finset.range (L-(j.val+1)),a (j.val+1+k))*b j.val := by
  rw [← scalar_majorant_formula a b u L]
  exact scalar_majorant B r e a b u ha hb hu L
end ExpandedBounds

end
end LTIntRelease.LTabs.A01
