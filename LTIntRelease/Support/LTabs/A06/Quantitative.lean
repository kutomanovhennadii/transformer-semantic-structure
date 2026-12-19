/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A01
import LTIntRelease.Support.LTabs.A06.Operations
import Mathlib

namespace LTIntRelease.LTabs.A06
open scoped BigOperators
open Set
noncomputable section

-- Contracts for arbitrary component maps. No implementation of
-- normalization, activation or attention is required by this module.
def RadiusBound {X Y : Type*} [Norm X] [Norm Y]
    (F : X → Y) (D : Set X) (r R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ x ∈ D, ‖x‖ ≤ r → ‖F x‖ ≤ R

def IncrementBound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : X → Y) (D : Set X) (x : X) (r R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ y ∈ D, ‖y-x‖ ≤ r → ‖F y-F x‖ ≤ R

def PairBound {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F : X → Y) (D : Set X) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, ‖F y-F x‖ ≤ L*‖y-x‖

theorem radius_comp {X Y Z : Type*} [Norm X] [Norm Y] [Norm Z]
    (F : X → Y) (G : Y → Z) (D : Set X) (E : Set Y)
    (r R S : ℝ) (hF : RadiusBound F D r R) (hG : RadiusBound G E R S) :
    RadiusBound (G ∘ F) {x ∈ D | F x ∈ E} r S := by
  refine ⟨hG.1, ?_⟩
  intro x hx hr
  exact hG.2 (F x) hx.2 (hF.2 x hx.1 hr)

theorem increment_comp {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (F : X → Y) (G : Y → Z) (D : Set X) (E : Set Y)
    (x : X) (r R S : ℝ) (hF : IncrementBound F D x r R)
    (hG : IncrementBound G E (F x) R S) :
    IncrementBound (G ∘ F) {y ∈ D | F y ∈ E} x r S := by
  refine ⟨hG.1, ?_⟩
  intro y hy hr
  exact hG.2 (F y) hy.2 (hF.2 y hy.1 hr)

theorem pair_comp {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (F : X → Y) (G : Y → Z) (D : Set X) (E : Set Y)
    (L K : ℝ) (hF : PairBound F D L) (hG : PairBound G E K) :
    PairBound (G ∘ F) {x ∈ D | F x ∈ E} (K*L) := by
  refine ⟨mul_nonneg hG.1 hF.1, ?_⟩
  intro x hx y hy
  calc
    ‖G (F y)-G (F x)‖ ≤ K*‖F y-F x‖ := hG.2 _ hx.2 _ hy.2
    _ ≤ K*(L*‖y-x‖) := mul_le_mul_of_nonneg_left (hF.2 _ hx.1 _ hy.1) hG.1
    _ = (K*L)*‖y-x‖ := by ring

theorem pair_sum {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (F G : X → Y) (D : Set X) (L K : ℝ)
    (hF : PairBound F D L) (hG : PairBound G D K) :
    PairBound (fun x => F x+G x) D (L+K) := by
  refine ⟨add_nonneg hF.1 hG.1, ?_⟩
  intro x hx y hy
  have he : F y+G y-(F x+G x)=(F y-F x)+(G y-G x) := by abel
  rw [he]
  calc
    _ ≤ ‖F y-F x‖+‖G y-G x‖ := norm_add_le _ _
    _ ≤ L*‖y-x‖+K*‖y-x‖ := add_le_add (hF.2 _ hx _ hy) (hG.2 _ hx _ hy)
    _ = (L+K)*‖y-x‖ := by ring

theorem pair_residual {X : Type*} [NormedAddCommGroup X]
    (C : X → X) (D : Set X) (L : ℝ) (hC : PairBound C D L) :
    PairBound (fun x => x+C x) D (1+L) := by
  apply pair_sum _ _ _ _ _ _ hC
  exact ⟨by norm_num, by intros; simp⟩

theorem radius_affine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : X →L[ℝ] Y) (b : Y) (D : Set X) (r : ℝ) (hr : 0≤r) :
    RadiusBound (fun x => W x+b) D r (‖W‖*r+‖b‖) := by
  refine ⟨add_nonneg (mul_nonneg (norm_nonneg _) hr) (norm_nonneg _), ?_⟩
  intro x hx h
  calc
    ‖W x+b‖ ≤ ‖W x‖+‖b‖ := norm_add_le _ _
    _ ≤ ‖W‖*‖x‖+‖b‖ := add_le_add_right (W.le_opNorm x) _
    _ ≤ ‖W‖*r+‖b‖ := add_le_add_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) _

theorem pair_affine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (W : X →L[ℝ] Y) (b : Y) (D : Set X) :
    PairBound (fun x => W x+b) D ‖W‖ := by
  refine ⟨norm_nonneg _, ?_⟩
  intro x hx y hy
  have h : W y+b-(W x+b)=W (y-x) := by rw [map_sub]; abel
  rw [h]
  exact W.le_opNorm _

theorem parallel_max {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (F : X → Y) (G : X → Z) (D : Set X) (E : Set X)
    (L K : ℝ) (hF : PairBound F D L) (hG : PairBound G E K) :
    PairBound (fun x => (F x,G x)) (D ∩ E) (max L K) := by
  refine ⟨le_trans hF.1 (le_max_left _ _), ?_⟩
  intro x hx y hy
  change max ‖F y-F x‖ ‖G y-G x‖ ≤ max L K * ‖y-x‖
  exact max_le (le_trans (hF.2 _ hx.1 _ hy.1)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (le_trans (hG.2 _ hx.2 _ hy.2)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

theorem compose_derivative {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : X → Y) (G : Y → Z) (x : X) (DF : X →L[ℝ] Y) (DG : Y →L[ℝ] Z)
    (hf : HasFDerivAt F DF x) (hg : HasFDerivAt G DG (F x)) :
    HasFDerivAt (G ∘ F) (DG.comp DF) x := hg.comp x hf

theorem same_parameter_derivative {X Y Z Θ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (F : X × Θ → Y) (G : Y × Θ → Z) (z : X × Θ)
    (DF : X × Θ →L[ℝ] Y) (DG : Y × Θ →L[ℝ] Z)
    (hf : HasFDerivAt F DF z) (hg : HasFDerivAt G DG (F z,z.2)) :
    HasFDerivAt (fun w => G (F w,w.2))
      (DG.comp (DF.prod (ContinuousLinearMap.snd ℝ X Θ))) z := by
  exact hg.comp z (hf.prodMk (ContinuousLinearMap.snd ℝ X Θ).hasFDerivAt)

-- Scalar coordinate inequalities. Their Euclidean finite-product bridge
-- must use the declared Euclidean norm, not Lean's default max norm on Pi.
theorem coordinate_square_bound {I : Type*} [Fintype I]
    (a b : I → ℝ) (L : ℝ) (hL : 0≤L)
    (h : ∀ i, |a i|≤L*|b i|) :
    (∑ i, (a i)^2) ≤ L^2 * ∑ i, (b i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hh := h i
  have h0 : 0≤L*|b i| := mul_nonneg hL (abs_nonneg _)
  nlinarith [abs_nonneg (a i), sq_abs (a i), sq_abs (b i),
    mul_self_le_mul_self (abs_nonneg (a i)) hh]

theorem scalar_product_delta (a a' b b' : ℝ) :
    a'*b'-a*b=(a'-a)*b'+a*(b'-b) := by ring

theorem scalar_product_bound (a a' b b' Ra Rb : ℝ)
    (ha : |a|≤Ra) (hb : |b'|≤Rb) :
    |a'*b'-a*b|≤Rb*|a'-a|+Ra*|b'-b| := by
  rw [scalar_product_delta]
  calc
    _ ≤ |(a'-a)*b'|+|a*(b'-b)| := abs_add_le _ _
    _ = |a'-a| * |b'|+|a| * |b'-b| := by rw [abs_mul,abs_mul]
    _ ≤ |a'-a| * Rb+Ra*|b'-b| := add_le_add
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ = _ := by ring

-- Fixed-weight attention bound: delta is counted once, after all heads.
theorem fixed_pattern_bound (L K delta A : ℝ)
    (hL : 0≤L) (hK : 0≤K) (hd : 0≤delta) (hA : 0≤A) :
    (1+L)*(K*A+delta) ≤ (1+L)*max 1 K*(A+delta) := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) K) hA
  have h2 := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) K) hd
  have h3 : K*A+delta ≤ max 1 K*(A+delta) := by
    rw [mul_add]
    simpa using add_le_add h1 h2
  calc
    _ ≤ (1+L)*(max 1 K*(A+delta)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = _ := by ring


def PositionBound {n m : ℕ} (M : Fin m → Fin n → ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) : Prop :=
  ∀ i,v i≤∑ j,M i j*u j

theorem position_comp {n m k : ℕ}
    (M : Fin m → Fin n → ℝ) (N : Fin k → Fin m → ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin k → ℝ)
    (hN : ∀ i j,0≤N i j) (hM : PositionBound M u v)
    (hV : PositionBound N v w) :
    PositionBound (fun i j=>∑ a,N i a*M a j) u w := by
  intro i
  calc
    w i ≤ ∑ a,N i a*v a := hV i
    _ ≤ ∑ a,N i a*(∑ j,M a j*u j) :=
      Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hM a) (hN i a))
    _ = ∑ j,(∑ a,N i a*M a j)*u j := by
      simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]

theorem position_sum {n m : ℕ}
    (M N : Fin m → Fin n → ℝ) (u : Fin n → ℝ) (v w : Fin m → ℝ)
    (hM : PositionBound M u v) (hN : PositionBound N u w) :
    PositionBound (fun i j=>M i j+N i j) u (fun i=>v i+w i) := by
  intro i
  simpa [add_mul,Finset.sum_add_distrib] using add_le_add (hM i) (hN i)

theorem same_prefix_matrix_product {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (a b c d : ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)+b • H)*
      (c • (1 : Matrix (Fin n) (Fin n) ℝ)+d • H)=
      (a*c) • (1 : Matrix (Fin n) (Fin n) ℝ)+(a*d+b*c) • H+
        (b*d) • (H*H) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    one_mul,mul_one,add_smul,smul_add,mul_comm]
  abel

def prefixMean (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>if j ≤ i then 1/((i.val:ℝ)+1) else 0

theorem prefixMean_not_projection :
    (prefixMean 2*prefixMean 2) 1 0 ≠ prefixMean 2 1 0 := by
  norm_num [prefixMean,Matrix.mul_apply,Fin.sum_univ_two]

-- Euclidean norm, not the default Pi max norm.
theorem euclidean_coordinate_bound {I : Type*} [Fintype I]
    (a b : EuclideanSpace ℝ I) (L : ℝ) (hL : 0≤L)
    (h : ∀ i,|a i|≤L*|b i|) : ‖a‖≤L*‖b‖ := by
  have ha : ‖a‖^2=∑ i,(a i)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [Real.norm_eq_abs,sq_abs]
  have hb : ‖b‖^2=∑ i,(b i)^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [Real.norm_eq_abs,sq_abs]
  have hh := coordinate_square_bound (fun i=>a i) (fun i=>b i) L hL h
  rw [← ha,← hb] at hh
  nlinarith [norm_nonneg a,mul_nonneg hL (norm_nonneg b)]

theorem euclidean_activation_bound {I : Type*} [Fintype I]
    (φ : ℝ → ℝ) (x y : EuclideanSpace ℝ I) (L : ℝ) (hL : 0≤L)
    (h : ∀ i,|φ (y i)-φ (x i)|≤L*|y i-x i|) :
    ‖(WithLp.equiv 2 _).symm (fun i=>φ (y i))-
      (WithLp.equiv 2 _).symm (fun i=>φ (x i))‖≤L*‖y-x‖ := by
  apply euclidean_coordinate_bound _ _ L hL
  intro i
  simpa using h i

theorem bilinear_delta_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (B : X → Y → Z) (a a' : X) (b b' : Y) (Ra Rb : ℝ)
    (hs : B a' b'-B a b=B (a'-a) b'+B a (b'-b))
    (h1 : ‖B (a'-a) b'‖≤Rb*‖a'-a‖)
    (h2 : ‖B a (b'-b)‖≤Ra*‖b'-b‖) :
    ‖B a' b'-B a b‖≤Rb*‖a'-a‖+Ra*‖b'-b‖ := by
  rw [hs]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

theorem bilinear_pair_bound {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (A : X → Y) (B : X → Z) (C : Y → Z → W) (D : Set X)
    (La Lb Ra Rb : ℝ) (hA : PairBound A D La) (hB : PairBound B D Lb)
    (hRa : 0≤Ra) (hRb : 0≤Rb)
    (hC : ∀ x ∈ D,∀ y ∈ D,
      ‖C (A y) (B y)-C (A x) (B x)‖≤
      Rb*‖A y-A x‖+Ra*‖B y-B x‖) :
    PairBound (fun x=>C (A x) (B x)) D (Rb*La+Ra*Lb) := by
  refine ⟨add_nonneg (mul_nonneg hRb hA.1) (mul_nonneg hRa hB.1),?_⟩
  intro x hx y hy
  calc
    _ ≤ Rb*‖A y-A x‖+Ra*‖B y-B x‖ := hC x hx y hy
    _ ≤ Rb*(La*‖y-x‖)+Ra*(Lb*‖y-x‖) := add_le_add
      (mul_le_mul_of_nonneg_left (hA.2 x hx y hy) hRb)
      (mul_le_mul_of_nonneg_left (hB.2 x hx y hy) hRa)
    _ = _ := by ring

theorem fixed_pattern_actual_bound {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (O : H→L[ℝ] E) (C : E→L[ℝ] H) (J : E→L[ℝ] E)
    (P : E→L[ℝ] E) (L K A delta : ℝ)
    (hL : 0≤L) (hK : 0≤K) (hA : 0≤A) (hd : 0≤delta)
    (hP : ‖P‖≤L) (hC : ‖O‖*‖C‖≤K*A) (hJ : ‖J‖≤delta) :
    ‖(ContinuousLinearMap.id ℝ E+P).comp (O.comp C+J)‖≤
      (1+L)*(K*A+delta) := by
  have hi : ‖(ContinuousLinearMap.id ℝ E)+P‖≤1+L := by
    refine le_trans (norm_add_le _ _) (add_le_add ?_ hP)
    exact ContinuousLinearMap.norm_id_le
  have hj : ‖O.comp C+J‖≤K*A+delta := by
    refine le_trans (norm_add_le _ _) (add_le_add ?_ hJ)
    exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _) hC
  exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
    (mul_le_mul hi hj (norm_nonneg _) (by linarith))


-- Exact Euclidean product bridge, from a coordinatewise diagonal bound.
def hadamard {I : Type*} [Fintype I] (a b : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ I := (WithLp.equiv 2 _).symm (fun i=>a i*b i)

theorem hadamard_bound {I : Type*} [Fintype I]
    (a b : EuclideanSpace ℝ I) (R : ℝ) (hR : 0≤R) (h : ∀ i,|b i|≤R) :
    ‖hadamard a b‖≤R*‖a‖ := by
  apply euclidean_coordinate_bound _ _ R hR
  intro i
  change |a i*b i|≤R*|a i|
  rw [abs_mul,mul_comm (R:ℝ)]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem hadamard_delta {I : Type*} [Fintype I]
    (a a' b b' : EuclideanSpace ℝ I) (Ra Rb : ℝ)
    (hRa : 0≤Ra) (hRb : 0≤Rb)
    (ha : ∀ i,|a i|≤Ra) (hb : ∀ i,|b' i|≤Rb) :
    ‖hadamard a' b'-hadamard a b‖≤Rb*‖a'-a‖+Ra*‖b'-b‖ := by
  apply bilinear_delta_bound _ _ _ _ _ Ra Rb
  · ext i
    exact scalar_product_delta (a i) (a' i) (b i) (b' i)
  · exact hadamard_bound _ _ Rb hRb hb
  · have he : hadamard a (b'-b)=hadamard (b'-b) a := by ext i; exact mul_comm _ _
    rw [he]
    exact hadamard_bound _ _ Ra hRa ha

theorem scalar_activation_segment (φ : ℝ→ℝ) (x y L : ℝ)
    (hL : 0≤L) (hf : DifferentiableOn ℝ φ (Set.uIcc x y))
    (h : ∀ t ∈ Set.uIcc x y,‖derivWithin φ (Set.uIcc x y) t‖≤L) :
    |φ y-φ x|≤L*|y-x| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_derivWithin_le hf h (convex_uIcc _ _)
    (Set.left_mem_uIcc) (Set.right_mem_uIcc)

theorem same_parameter_domain {X Y Z Θ : Type*}
    (F : X×Θ→Y) (G : Y×Θ→Z) (D : Set (X×Θ)) (E : Set (Y×Θ)) :
    {w ∈ D | (F w,w.2) ∈ E} = D ∩ (fun w=> (F w,w.2)) ⁻¹' E := rfl

theorem parallel_domain {X Y Z : Type*} (D E : Set X)
    (F : X→Y) (G : X→Z) (x : X) :
    x∈D∩E ↔ x∈D ∧ x∈E := Iff.rfl


-- Finite products of arbitrary output spaces with the declared L2 product norm.
theorem parallel_l2 {I X : Type*} [Fintype I] [NormedAddCommGroup X]
    {Y : I→Type*} [∀ j,NormedAddCommGroup (Y j)]
    (F : ∀ j,X→Y j) (D : Set X) (L : I→ℝ)
    (h : ∀ j,PairBound (F j) D (L j)) :
    PairBound (fun x => (WithLp.equiv 2 (∀ j,Y j)).symm (fun j=>F j x))
      D (Real.sqrt (∑ j,(L j)^2)) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  intro x hx y hy
  let z : PiLp 2 Y := (WithLp.equiv 2 (∀ j,Y j)).symm (fun j=>F j y-F j x)
  change ‖z‖≤Real.sqrt (∑ j,(L j)^2)*‖y-x‖
  have hz : ‖z‖^2≤(∑ j,(L j)^2)*‖y-x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have h1 := (h i).2 x hx y hy
    have h0 : 0≤L i*‖y-x‖ := mul_nonneg (h i).1 (norm_nonneg _)
    change ‖F i y-F i x‖^2≤L i^2*‖y-x‖^2
    nlinarith [mul_self_le_mul_self (norm_nonneg (F i y-F i x)) h1]
  have hsum : 0≤∑ j,(L j)^2 := Finset.sum_nonneg (fun j _=>sq_nonneg (L j))
  nlinarith [Real.sq_sqrt hsum,
    norm_nonneg z,mul_nonneg (Real.sqrt_nonneg (∑ j,(L j)^2)) (norm_nonneg (y-x))]

theorem l2_le_sum {I : Type*} [Fintype I] {Y : I→Type*}
    [∀ j,NormedAddCommGroup (Y j)] (z : PiLp 2 Y) :
    ‖z‖≤∑ j,‖z j‖ := by
  let S := ∑ j,‖z j‖
  have hS : 0≤S := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have h : ‖z‖^2≤S^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ j,‖z j‖*S := by
        apply Finset.sum_le_sum
        intro j hj
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (fun k _=>norm_nonneg (z k)) (Finset.mem_univ j)) (norm_nonneg _)
      _ = S^2 := by rw [← Finset.sum_mul,pow_two]
  nlinarith [norm_nonneg z]

theorem fixed_concat_bound {I X : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : I→Type*} [∀ j,NormedAddCommGroup (Y j)] [∀ j,NormedSpace ℝ (Y j)]
    (W : ∀ j,X→L[ℝ] Y j) (C : X→L[ℝ] PiLp 2 Y)
    (α : I→ℝ) (M : ℝ) (hM : 0≤M)
    (hα : ∀ j,0≤α j) (hW : ∀ j,‖W j‖≤M)
    (hC : ∀ x j,C x j=α j • W j x) :
    ‖C‖≤M*∑ j,α j := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hM (Finset.sum_nonneg (fun j _=>hα j)))
  intro x
  calc
    ‖C x‖≤∑ j,‖C x j‖ := l2_le_sum _
    _ ≤ ∑ j,α j*(M*‖x‖) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hC,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hα j)]
      exact mul_le_mul_of_nonneg_left
        (le_trans ((W j).le_opNorm x)
          (mul_le_mul_of_nonneg_right (hW j) (norm_nonneg x))) (hα j)
    _ = (M*∑ j,α j)*‖x‖ := by rw [← Finset.sum_mul]; ring

theorem fixed_head_residual_bound {I X : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : I→Type*} [∀ j,NormedAddCommGroup (Y j)] [∀ j,NormedSpace ℝ (Y j)]
    (W : ∀ j,X→L[ℝ] Y j) (C : X→L[ℝ] PiLp 2 Y)
    (O : PiLp 2 Y→L[ℝ] X) (P J : X→L[ℝ] X)
    (α : I→ℝ) (M L δ : ℝ) (hM : 0≤M) (hL : 0≤L) (hd : 0≤δ)
    (hα : ∀ j,0≤α j) (hW : ∀ j,‖W j‖≤M)
    (hC : ∀ x j,C x j=α j • W j x) (hP : ‖P‖≤L) (hJ : ‖J‖≤δ) :
    ‖(ContinuousLinearMap.id ℝ X+P).comp (O.comp C+J)‖≤
      (1+L)*(‖O‖*M*(∑ j,α j)+δ) := by
  apply fixed_pattern_actual_bound O C J P L (‖O‖*M) (∑ j,α j) δ hL
    (mul_nonneg (norm_nonneg _) hM) (Finset.sum_nonneg (fun j _=>hα j)) hd hP
    _ hJ
  have h := mul_le_mul_of_nonneg_left (fixed_concat_bound W C α M hM hα hW hC)
    (norm_nonneg O)
  simpa [mul_assoc] using h

theorem scalar_activation_c1 {D : Set ℝ} (φ : ℝ→ℝ)
    (ho : IsOpen D) (hφ : ContDiffOn ℝ 1 φ D)
    (x y L : ℝ) (hs : Set.MapsTo (A01.segment x (y-x)) (Set.Icc (0:ℝ) 1) D)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1,‖fderiv ℝ φ (A01.segment x (y-x) t)‖≤L) :
    |φ y-φ x|≤L*|y-x| := by
  have h1 := A01.exact_increment_norm_le φ D ho hφ x (y-x) hs L h
  have he : x+(y-x)=y := by ring
  simpa [he,Real.norm_eq_abs] using h1


theorem pointwise_max_bound {I : Type*} [Fintype I]
    (a b : I→ℝ) (L : ℝ) (hL : 0≤L)
    (h : ∀ i,|a i|≤L*|b i|) : ‖a‖≤L*‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))]
  intro i
  rw [Real.norm_eq_abs]
  exact le_trans (h i) (mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm b i) hL)

theorem derivative_sum {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F G : X→Y) (x : X) (DF DG : X→L[ℝ] Y)
    (hf : HasFDerivAt F DF x) (hg : HasFDerivAt G DG x) :
    HasFDerivAt (fun z=>F z+G z) (DF+DG) x := hf.add hg

theorem derivative_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X→X) (x : X) (DF : X→L[ℝ] X) (hf : HasFDerivAt F DF x) :
    HasFDerivAt (fun z=>z+F z) (ContinuousLinearMap.id ℝ X+DF) x :=
  (hasFDerivAt_id x).add hf

theorem same_parameter_C1 {X Y Z Θ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (F : X×Θ→Y) (G : Y×Θ→Z) (D : Set (X×Θ)) (E : Set (Y×Θ))
    (hf : ContDiffOn ℝ 1 F D) (hg : ContDiffOn ℝ 1 G E) :
    ContDiffOn ℝ 1 (fun w=>G (F w,w.2)) {w ∈ D | (F w,w.2) ∈ E} := by
  have hsub : {w ∈ D | (F w,w.2) ∈ E} ⊆ D := fun _ h=>h.1
  exact hg.comp ((hf.mono hsub).prodMk contDiff_snd.contDiffOn) (fun _ h=>h.2)

theorem position_residual {n : ℕ} (M : Fin n→Fin n→ℝ)
    (u v : Fin n→ℝ) (h : PositionBound M u v) :
    PositionBound (fun i j=> (if i=j then 1 else 0)+M i j) u (fun i=>u i+v i) := by
  apply position_sum (fun i j=>if i=j then 1 else 0) M u u v _ h
  intro i
  simp

end
end LTIntRelease.LTabs.A06
