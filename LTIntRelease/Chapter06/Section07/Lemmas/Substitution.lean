/- Auxiliary lemmas for Section 6.7 of the paper: the substitution for an individual recipient. The squares of
the natural and of the mixed error as means over the class and the residual, the coupling of the two laws, the
orthogonality for an affine approximation, the bounds by blocks. They are not statements of the paper. -/
import LTIntRelease.Chapter06.Section07.Lemmas.Taylor

namespace LTIntRelease.LTInt.Ch6
open Finset
open LTIntRelease.LTInt.P05 (FiniteCoupling)
noncomputable section
universe u v w

/-! ### Root-mean-square norms -/

section Norms
variable {P : Type*} [Fintype P] {p : P → ℝ} (hp : ∀ a, 0 ≤ p a)
include hp

theorem rowNorm_sq {W : Type*} [NormedAddCommGroup W] (A : P → W) :
    rowNorm p A ^ 2 = ∑ a, p a * ‖A a‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _))

theorem rowNorm_mono {W : Type*} [NormedAddCommGroup W] {A : P → W} {B : P → ℝ} (h : ∀ a, ‖A a‖ ≤ B a) :
    rowNorm p A ≤ rowNorm p B := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp a))
  rw [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2

theorem rowNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → P → ℝ) :
    rowNorm p (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, rowNorm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    unfold rowNorm
    simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (joint_gap_rowNorm_add_le hp (f i) fun a => ∑ i ∈ s, f i a).trans (add_le_add_left ih _)

/-- The root-mean-square norm of a remainder that is bounded by the blocks of the increment. -/
theorem block_remainder {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] {e : P → W}
    {n : P → ι → ℝ} (hn : ∀ a i, 0 ≤ n a i) {m S : ι → ℝ} (hm : ∀ a i, n a i ≤ m i) (hS : ∀ i, 0 ≤ S i)
    (hnS : ∀ i, ∑ a, p a * n a i ^ 2 ≤ S i ^ 2) {K : ι → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (he : ∀ a, ‖e a‖ ≤ (∑ i, ∑ j, K i j * (n a i * n a j)) / 2) (hP : Nonempty P) :
    rowNorm p e ≤ (∑ i, ∑ j, K i j * (m i * S j)) / 2 := by
  obtain ⟨a₀⟩ := hP
  have hm0 : ∀ i, 0 ≤ m i := fun i => (hn a₀ i).trans (hm a₀ i)
  have h1 : ∀ a, ‖e a‖ ≤ ∑ i, ∑ j, K i j / 2 * (n a i * n a j) := fun a => by
    refine (he a).trans (le_of_eq ?_)
    simp only [sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  refine (rowNorm_mono hp h1).trans ((rowNorm_sum_le hp univ fun i a =>
    ∑ j, K i j / 2 * (n a i * n a j)).trans ?_)
  rw [sum_div]
  refine sum_le_sum fun i _ => (rowNorm_sum_le hp univ fun j a => K i j / 2 * (n a i * n a j)).trans ?_
  rw [sum_div]
  refine sum_le_sum fun j _ => ?_
  have hk : 0 ≤ K i j / 2 * m i := mul_nonneg (div_nonneg (hK i j) zero_le_two) (hm0 i)
  have h2 : rowNorm p (fun a => K i j / 2 * (n a i * n a j)) ≤ K i j / 2 * m i * S j := by
    refine price_le_of_sq_le (mul_nonneg hk (hS j)) ?_
    rw [rowNorm_sq hp, mul_pow (K i j / 2 * m i)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hnS j) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have h3 : n a i ^ 2 ≤ m i ^ 2 := pow_le_pow_left₀ (hn a i) (hm a i) 2
    have h4 : 0 ≤ (K i j / 2) ^ 2 * (p a * n a j ^ 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (hp a) (sq_nonneg _))
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    calc p a * (K i j / 2 * (n a i * n a j)) ^ 2 = n a i ^ 2 * ((K i j / 2) ^ 2 * (p a * n a j ^ 2)) := by ring
      _ ≤ m i ^ 2 * ((K i j / 2) ^ 2 * (p a * n a j ^ 2)) := h5
      _ = _ := by ring
  exact h2.trans (le_of_eq (by ring))

end Norms

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
  {𝒵 : Type w} [NormedAddCommGroup 𝒵] [InnerProductSpace ℝ 𝒵]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

include D in
theorem nonempty_X : Nonempty X := by
  by_contra h
  haveI := not_nonempty_iff.1 h
  have h1 := D.μ_sum
  rw [Finset.univ_eq_empty, sum_empty] at h1
  exact zero_ne_one h1

theorem cnorm_mul {a : ℝ} (ha : 0 ≤ a) (k : C → ℝ) : D.cnorm (fun c => a * k c) = a * D.cnorm k := by
  refine (pow_left_inj₀ (D.cnorm_nonneg _) (mul_nonneg ha (D.cnorm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, cnorm_sq, cnorm_sq, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The natural error `ε` through the states. -/
theorem natural_error_eq (Z : X → 𝒵) (G : C → 𝒵 → E) (f : S₀ → C → E) :
    D.tnorm (D.natural (D.response G Z) - D.target f) = D.tnorm fun x c => G c (Z x) - f (D.S x) c := by
  refine congrArg D.tnorm (funext fun x => funext fun c => ?_)
  show G c (D.substituted Z (some (D.S x)) x) - f (D.S x) c = _
  rw [substituted_natural]

/-- A table through its columns. -/
theorem tnorm_le_columns {T : X → C → E} {κ : ℝ} {k : C → ℝ} (hκ : 0 ≤ κ)
    (h : ∀ c, rowNorm D.μ (fun x => T x c) ≤ κ * k c) : D.tnorm T ≤ κ * D.cnorm k := by
  refine price_le_of_sq_le (mul_nonneg hκ (D.cnorm_nonneg _)) ?_
  rw [mul_pow, tnorm_sq, cnorm_sq, sum_comm, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h1 := pow_le_pow_left₀ (show 0 ≤ rowNorm D.μ (fun x => T x c) from Real.sqrt_nonneg _) (h c) 2
  rw [rowNorm_sq fun x => (D.μ_pos x).le] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (D.ν_pos c).le
  rw [mul_sum] at h2
  calc ∑ x, D.μ x * D.ν c * ‖T x c‖ ^ 2 = ∑ x, D.ν c * (D.μ x * ‖T x c‖ ^ 2) :=
        sum_congr rfl fun x _ => by ring
    _ ≤ D.ν c * (κ * k c) ^ 2 := h2
    _ = κ ^ 2 * (D.ν c * ‖k c‖ ^ 2) := by
      rw [Real.norm_eq_abs, sq_abs]
      ring

/-- A table bounded by a product of a function of the prefix and a function of the context. -/
theorem tnorm_le_product {T : X → C → E} {m : X → ℝ} {k : C → ℝ} (h : ∀ x c, ‖T x c‖ ≤ k c * m x) :
    D.tnorm T ≤ D.cnorm k * Real.sqrt (∑ x, D.μ x * m x ^ 2) := by
  have hm : 0 ≤ ∑ x, D.μ x * m x ^ 2 := sum_nonneg fun x _ => mul_nonneg (D.μ_pos x).le (sq_nonneg _)
  refine price_le_of_sq_le (mul_nonneg (D.cnorm_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt hm, tnorm_sq, cnorm_sq, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun c _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h x c) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (D.μ_pos x).le (D.ν_pos c).le)
  rw [Real.norm_eq_abs, sq_abs]
  calc _ ≤ _ := h2
    _ = _ := by ring

theorem pairWeight_nonneg (q : X × X × C) : 0 ≤ D.μ q.1 * D.μ q.2.1 * D.ν q.2.2 :=
  mul_nonneg (mul_nonneg (D.μ_pos _).le (D.μ_pos _).le) (D.ν_pos _).le

theorem pairNorm_nonneg (F : X → X → C → E) : 0 ≤ D.pairNorm F := Real.sqrt_nonneg _

theorem pairNorm_sq (F : X → X → C → E) :
    D.pairNorm F ^ 2 = ∑ x, D.μ x * ∑ y, D.μ y * ∑ c, D.ν c * ‖F x y c‖ ^ 2 := by
  unfold pairNorm
  rw [rowNorm_sq D.pairWeight_nonneg, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun c _ => by ring

theorem pairNorm_add_le (F F' : X → X → C → E) :
    D.pairNorm (fun x y c => F x y c + F' x y c) ≤ D.pairNorm F + D.pairNorm F' :=
  joint_gap_rowNorm_add_le D.pairWeight_nonneg (fun q : X × X × C => F q.1 q.2.1 q.2.2)
    fun q => F' q.1 q.2.1 q.2.2

/-- The same for the independent recipient and donor. -/
theorem pairNorm_le_columns {F : X → X → C → E} {κ : ℝ} {k : C → ℝ} (hκ : 0 ≤ κ)
    (h : ∀ c, rowNorm (fun q : X × X => D.μ q.1 * D.μ q.2) (fun q => F q.1 q.2 c) ≤ κ * k c) :
    D.pairNorm F ≤ κ * D.cnorm k := by
  refine price_le_of_sq_le (mul_nonneg hκ (D.cnorm_nonneg _)) ?_
  have h0 : ∑ x, D.μ x * ∑ y, D.μ y * ∑ c, D.ν c * ‖F x y c‖ ^ 2 =
      ∑ c, D.ν c * ∑ q : X × X, D.μ q.1 * D.μ q.2 * ‖F q.1 q.2 c‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, mul_sum]
    refine (sum_congr rfl fun x _ => sum_comm).trans (sum_comm.trans ?_)
    exact sum_congr rfl fun c _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [mul_pow, pairNorm_sq, cnorm_sq, h0, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have h1 := pow_le_pow_left₀ (show 0 ≤ rowNorm (fun q : X × X => D.μ q.1 * D.μ q.2)
    (fun q => F q.1 q.2 c) from Real.sqrt_nonneg _) (h c) 2
  rw [rowNorm_sq fun q : X × X => mul_nonneg (D.μ_pos q.1).le (D.μ_pos q.2).le] at h1
  refine (mul_le_mul_of_nonneg_left h1 (D.ν_pos c).le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, sq_abs]
  ring

variable (Z : X → 𝒵)

/-- The mean squared error over the contexts for the class `s` and the residual `r`. -/
def rowCost (h : C → 𝒵 → E) (φ : S₀ → C → E) (s : S₀) (r : 𝒵) : ℝ :=
  ∑ c, D.ν c * ‖h c (D.mean Z + D.record Z (some s) + r) - φ s c‖ ^ 2

theorem rowCost_nonneg (h : C → 𝒵 → E) (φ : S₀ → C → E) (s : S₀) (r : 𝒵) : 0 ≤ D.rowCost Z h φ s r :=
  sum_nonneg fun c _ => mul_nonneg (D.ν_pos c).le (sq_nonneg _)

theorem natural_state (x : X) : Z x = D.mean Z + D.record Z (some (D.S x)) + D.residual Z x :=
  (D.substituted_natural Z x).symm

/-- The mean over the prefixes as a mean over the classes and the conditional laws. -/
theorem sum_natural (F : S₀ → 𝒵 → ℝ) (R : X → 𝒵) : ∑ x, D.μ x * F (D.S x) (R x) =
    ∑ s, D.mass s * ∑ x, D.classWeight s x * F s (R x) := by
  have h := D.mean_eq_classes fun x => F (D.S x) (R x)
  refine Eq.trans h (sum_congr rfl fun s _ => ?_)
  rw [D.classMean_congr (g' := fun x => F s (R x)) fun x hx => by rw [hx], D.classMean_eq]
  rfl

theorem natural_sq (h : C → 𝒵 → E) (φ : S₀ → C → E) :
    D.tnorm (fun x c => h c (Z x) - φ (D.S x) c) ^ 2 =
      ∑ s, D.mass s * ∑ x, D.classWeight s x * D.rowCost Z h φ s (D.residual Z x) := by
  rw [tnorm_sq, ← D.sum_natural (D.rowCost Z h φ) (D.residual Z)]
  refine sum_congr rfl fun x _ => ?_
  unfold rowCost
  rw [← D.natural_state Z x, mul_sum]
  exact sum_congr rfl fun c _ => mul_assoc _ _ _

theorem mixed_sq (h : C → 𝒵 → E) (φ : S₀ → C → E) :
    D.pairNorm (fun x y c => h c (D.mixedState Z x y) - φ (D.S y) c) ^ 2 =
      ∑ s, D.mass s * ∑ x, D.μ x * D.rowCost Z h φ s (D.residual Z x) := by
  rw [pairNorm_sq]
  have h1 : ∀ x, ∑ y, D.μ y * ∑ c, D.ν c * ‖h c (D.mixedState Z x y) - φ (D.S y) c‖ ^ 2 =
      ∑ s, D.mass s * D.rowCost Z h φ s (D.residual Z x) := fun x =>
    D.sum_class_function fun s => D.rowCost Z h φ s (D.residual Z x)
  rw [sum_congr rfl fun x _ => by rw [h1 x]]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring

/-- The mixed error exceeds the natural one by at most the transport of the residual laws. -/
theorem mixed_le_transport {h : C → 𝒵 → E} (φ : S₀ → C → E) {L : C → ℝ}
    (hL : ∀ c s x y, ‖h c (D.mean Z + D.record Z (some s) + D.residual Z x) -
      h c (D.mean Z + D.record Z (some s) + D.residual Z y)‖ ≤ L c * ‖D.residual Z x - D.residual Z y‖) :
    D.pairNorm (fun x y c => h c (D.mixedState Z x y) - φ (D.S y) c) ≤
      D.tnorm (fun x c => h c (Z x) - φ (D.S x) c) + D.cnorm L * D.lawDifference 2 (D.residual Z) := by
  obtain ⟨R, hR⟩ : ∃ R, R = D.residual Z := ⟨_, rfl⟩
  choose γ hγ using D.exists_class_optimal R 2
  obtain ⟨w, hw⟩ : ∃ w : S₀ × lawSupport R × lawSupport R × C → ℝ,
      w = fun q => D.mass q.1 * (γ q.1).mass q.2.1 q.2.2.1 * D.ν q.2.2.2 := ⟨_, rfl⟩
  have hw0 : ∀ q, 0 ≤ w q := fun q => by
    rw [hw]
    exact mul_nonneg (mul_nonneg (D.mass_pos _).le ((γ q.1).nonneg _ _)) (D.ν_pos _).le
  have hsum : ∀ g : S₀ → lawSupport R → lawSupport R → C → ℝ, ∑ q, w q * g q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ s, D.mass s * ∑ d, ∑ d', (γ s).mass d d' * ∑ c, D.ν c * g s d d' c := by
    intro g
    rw [hw, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun d' _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  obtain ⟨A, hA⟩ : ∃ A : S₀ × lawSupport R × lawSupport R × C → E,
      A = fun q => h q.2.2.2 (D.mean Z + D.record Z (some q.1) + q.2.1) - φ q.1 q.2.2.2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : S₀ × lawSupport R × lawSupport R × C → E,
      B = fun q => h q.2.2.2 (D.mean Z + D.record Z (some q.1) + q.2.2.1) - φ q.1 q.2.2.2 := ⟨_, rfl⟩
  have hAn : rowNorm w A = D.tnorm (fun x c => h c (Z x) - φ (D.S x) c) := by
    refine (pow_left_inj₀ (show 0 ≤ rowNorm w A from Real.sqrt_nonneg _) (D.tnorm_nonneg _) two_ne_zero).1 ?_
    rw [D.natural_sq Z h φ, rowNorm_sq hw0, hA]
    refine (hsum fun s d _ c => ‖h c (D.mean Z + D.record Z (some s) + d) - φ s c‖ ^ 2).trans ?_
    refine sum_congr rfl fun s _ => ?_
    rw [← hR, ← law_real (D.classWeight s) R]
    refine congrArg _ (sum_congr rfl fun d _ => ?_)
    rw [← sum_mul, (γ s).left d]
    rfl
  have hBn : rowNorm w B = D.pairNorm (fun x y c => h c (D.mixedState Z x y) - φ (D.S y) c) := by
    refine (pow_left_inj₀ (show 0 ≤ rowNorm w B from Real.sqrt_nonneg _) (D.pairNorm_nonneg _) two_ne_zero).1 ?_
    rw [D.mixed_sq Z h φ, rowNorm_sq hw0, hB]
    refine (hsum fun s _ d' c => ‖h c (D.mean Z + D.record Z (some s) + d') - φ s c‖ ^ 2).trans ?_
    refine sum_congr rfl fun s _ => ?_
    rw [← hR, ← law_real D.μ R, sum_comm]
    refine congrArg _ (sum_congr rfl fun d _ => ?_)
    rw [← sum_mul, (γ s).right d]
    rfl
  have hd : rowNorm w (fun q => B q - A q) ≤ D.cnorm L * D.lawDifference 2 R := by
    refine price_le_of_sq_le (mul_nonneg (D.cnorm_nonneg _) (D.lawDifference_nonneg R 2)) ?_
    rw [rowNorm_sq hw0, mul_pow, D.lawDifference_sq, hA, hB]
    refine le_trans (le_of_eq (hsum fun s d d' c => ‖h c (D.mean Z + D.record Z (some s) + d') - φ s c -
      (h c (D.mean Z + D.record Z (some s) + d) - φ s c)‖ ^ 2)) ?_
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [hγ s, transportCost_two_sq]
    have h1 : ∀ d d', (γ s).mass d d' * ∑ c, D.ν c * ‖h c (D.mean Z + D.record Z (some s) + d') - φ s c -
        (h c (D.mean Z + D.record Z (some s) + d) - φ s c)‖ ^ 2 ≤
        D.cnorm L ^ 2 * ((γ s).mass d d' * ‖(d : 𝒵) - d'‖ ^ 2) := by
      intro d d'
      have h2 : ∑ c, D.ν c * ‖h c (D.mean Z + D.record Z (some s) + d') - φ s c -
          (h c (D.mean Z + D.record Z (some s) + d) - φ s c)‖ ^ 2 ≤ D.cnorm L ^ 2 * ‖(d : 𝒵) - d'‖ ^ 2 := by
        rw [cnorm_sq, sum_mul]
        refine sum_le_sum fun c _ => ?_
        obtain ⟨x, hx⟩ := of_lawSupport d
        obtain ⟨y, hy⟩ := of_lawSupport d'
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (hL c s y x) 2
        rw [← hR, hx, hy, mul_pow, norm_sub_rev (d' : 𝒵) d] at h3
        rw [sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (D.ν_pos c).le
      refine (mul_le_mul_of_nonneg_left h2 ((γ s).nonneg d d')).trans (le_of_eq (by ring))
    have h4 : ∑ d, ∑ d', (γ s).mass d d' * ∑ c, D.ν c * ‖h c (D.mean Z + D.record Z (some s) + d') - φ s c -
        (h c (D.mean Z + D.record Z (some s) + d) - φ s c)‖ ^ 2 ≤
        D.cnorm L ^ 2 * ∑ d, ∑ d', (γ s).mass d d' * ‖(d : 𝒵) - d'‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun d' _ => h1 d d'
    exact (mul_le_mul_of_nonneg_left h4 (D.mass_pos s).le).trans (le_of_eq (by ring))
  have h5 := joint_gap_rowNorm_add_le hw0 A fun q => B q - A q
  have h6 : (fun q => A q + (B q - A q)) = B := funext fun q => add_sub_cancel _ _
  rw [h6, hBn, hAn] at h5
  rw [← hR]
  linarith

/-! ### The orthogonality of the record and the residual -/

/-- The second moment of a function of the class plus a linear function of the residual: it is the same for the
independent and for the natural pair. -/
theorem moment_same {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a : S₀ → W)
    (T : 𝒵 →ₗ[ℝ] W) :
    ∑ s, D.mass s * ∑ x, D.μ x * ‖a s + T (D.residual Z x)‖ ^ 2 =
        ∑ s, D.mass s * ‖a s‖ ^ 2 + ∑ x, D.μ x * ‖T (D.residual Z x)‖ ^ 2 ∧
      ∑ s, D.mass s * ∑ x, D.classWeight s x * ‖a s + T (D.residual Z x)‖ ^ 2 =
        ∑ s, D.mass s * ‖a s‖ ^ 2 + ∑ x, D.μ x * ‖T (D.residual Z x)‖ ^ 2 := by
  constructor
  · have h1 : ∑ x, D.μ x • T (D.residual Z x) = 0 := by
      have h2 := D.mean_residual Z
      have h3 := congrArg T h2
      rw [map_zero] at h3
      simp only [mean, map_sum, map_smul] at h3
      exact h3
    have h2 : ∀ s, ∑ x, D.μ x * ‖a s + T (D.residual Z x)‖ ^ 2 =
        ∑ x, D.μ x * ‖T (D.residual Z x)‖ ^ 2 + ‖a s‖ ^ 2 := fun s => by
      rw [← variance_and_bias D.μ D.μ_sum _ h1 (a s)]
      exact sum_congr rfl fun x _ => by rw [add_comm]
    rw [sum_congr rfl fun s _ => by rw [h2 s, mul_add], sum_add_distrib, ← sum_mul, D.mass_sum, one_mul,
      add_comm]
  · have h1 : ∀ s, ∑ x, D.classWeight s x • T (D.residual Z x) = 0 := fun s => by
      have h2 := D.classMean_residual Z s
      rw [D.classMean_eq] at h2
      have h3 := congrArg T h2
      rw [map_zero] at h3
      simp only [map_sum, map_smul] at h3
      exact h3
    have h2 : ∀ s, ∑ x, D.classWeight s x * ‖a s + T (D.residual Z x)‖ ^ 2 =
        ∑ x, D.classWeight s x * ‖T (D.residual Z x)‖ ^ 2 + ‖a s‖ ^ 2 := fun s => by
      rw [← variance_and_bias (D.classWeight s) (D.classWeight_sum s) _ (h1 s) (a s)]
      exact sum_congr rfl fun x _ => by rw [add_comm]
    rw [sum_congr rfl fun s _ => by rw [h2 s, mul_add], sum_add_distrib,
      ← D.sum_natural (fun _ r => ‖T r‖ ^ 2) (D.residual Z), add_comm]

/-- For an affine continuation the mixed error equals the natural one. -/
theorem affine_mixed_eq (a : C → E) (T : C → 𝒵 →ₗ[ℝ] E) (f : S₀ → C → E) :
    D.pairNorm (fun x y c => a c + T c (D.mixedState Z x y - D.mean Z) - f (D.S y) c) =
      D.tnorm fun x c => a c + T c (Z x - D.mean Z) - f (D.S x) c := by
  refine (pow_left_inj₀ (D.pairNorm_nonneg _) (D.tnorm_nonneg _) two_ne_zero).1 ?_
  rw [D.mixed_sq Z (fun c z => a c + T c (z - D.mean Z)) f, D.natural_sq Z (fun c z => a c + T c (z - D.mean Z)) f]
  have h1 : ∀ s r, D.rowCost Z (fun c z => a c + T c (z - D.mean Z)) f s r =
      ∑ c, D.ν c * ‖(a c + T c (D.record Z (some s)) - f s c) + T c r‖ ^ 2 := by
    intro s r
    unfold rowCost
    refine sum_congr rfl fun c _ => ?_
    have h2 : a c + T c (D.mean Z + D.record Z (some s) + r - D.mean Z) - f s c =
        (a c + T c (D.record Z (some s)) - f s c) + T c r := by
      rw [show D.mean Z + D.record Z (some s) + r - D.mean Z = D.record Z (some s) + r by abel, map_add]
      abel
    show D.ν c * ‖a c + T c (D.mean Z + D.record Z (some s) + r - D.mean Z) - f s c‖ ^ 2 = _
    rw [h2]
  have h3 : ∀ p : S₀ → X → ℝ, ∑ s, D.mass s * ∑ x, p s x *
      D.rowCost Z (fun c z => a c + T c (z - D.mean Z)) f s (D.residual Z x) =
      ∑ c, D.ν c * ∑ s, D.mass s * ∑ x, p s x *
        ‖(a c + T c (D.record Z (some s)) - f s c) + T c (D.residual Z x)‖ ^ 2 := by
    intro p
    simp only [h1, mul_sum]
    rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [h3 fun _ x => D.μ x, h3 fun s x => D.classWeight s x]
  refine sum_congr rfl fun c _ => ?_
  have h4 := D.moment_same Z (fun s => a c + T c (D.record Z (some s)) - f s c) (T c)
  rw [h4.1, h4.2]

/-! ### Equal records -/

/-- The least weighted sum of the squared distances to two points. -/
theorem two_points_le {W : Type*} [NormedAddCommGroup W] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g p q : W) :
    a * b / (a + b) * ‖p - q‖ ^ 2 ≤ a * ‖g - p‖ ^ 2 + b * ‖g - q‖ ^ 2 := by
  have h1 : ‖p - q‖ ≤ ‖g - p‖ + ‖g - q‖ := by
    have h2 := norm_sub_le (g - q) (g - p)
    rw [sub_sub_sub_cancel_left] at h2
    linarith
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos ha hb)]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos ha hb).le
  nlinarith [sq_nonneg (a * ‖g - p‖ - b * ‖g - q‖)]

/-- If the records of two classes coincide, then the substitution error is bounded from below. -/
theorem same_record_bound (G : C → 𝒵 → E) (f : S₀ → C → E) {s t : S₀} (hst : s ≠ t)
    (hj : D.record Z (some s) = D.record Z (some t)) :
    Real.sqrt (D.mass s * D.mass t / (D.mass s + D.mass t)) * D.cnorm (fun c => f s c - f t c) ≤
      D.individualError G Z f := by
  classical
  have hs := D.mass_pos s
  have ht := D.mass_pos t
  have hk : 0 ≤ D.mass s * D.mass t / (D.mass s + D.mass t) := (div_pos (mul_pos hs ht) (add_pos hs ht)).le
  refine price_le_of_sq_le (D.pairNorm_nonneg _) ?_
  have hE : D.individualError G Z f ^ 2 =
      ∑ s, D.mass s * ∑ x, D.μ x * D.rowCost Z G f s (D.residual Z x) := D.mixed_sq Z G f
  rw [hE, mul_pow, Real.sq_sqrt hk]
  have h1 : ∑ s' ∈ ({s, t} : Finset S₀), D.mass s' * ∑ x, D.μ x * D.rowCost Z G f s' (D.residual Z x) ≤
      ∑ s, D.mass s * ∑ x, D.μ x * D.rowCost Z G f s (D.residual Z x) :=
    sum_le_univ_sum_of_nonneg fun s' => mul_nonneg (D.mass_pos s').le
      (sum_nonneg fun x _ => mul_nonneg (D.μ_pos x).le (D.rowCost_nonneg Z G f s' _))
  rw [sum_pair hst] at h1
  refine le_trans ?_ h1
  have h2 : ∀ x, D.mass s * D.mass t / (D.mass s + D.mass t) * D.cnorm (fun c => f s c - f t c) ^ 2 ≤
      D.mass s * D.rowCost Z G f s (D.residual Z x) + D.mass t * D.rowCost Z G f t (D.residual Z x) := by
    intro x
    unfold rowCost
    rw [← hj, cnorm_sq, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have h3 := two_points_le hs ht (G c (D.mean Z + D.record Z (some s) + D.residual Z x)) (f s c) (f t c)
    have h4 := mul_le_mul_of_nonneg_left h3 (D.ν_pos c).le
    linarith
  have h5 : ∑ x, D.μ x * (D.mass s * D.mass t / (D.mass s + D.mass t) *
      D.cnorm (fun c => f s c - f t c) ^ 2) ≤ ∑ x, D.μ x * (D.mass s * D.rowCost Z G f s (D.residual Z x) +
        D.mass t * D.rowCost Z G f t (D.residual Z x)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 x) (D.μ_pos x).le
  rw [← sum_mul, D.μ_sum, one_mul] at h5
  refine h5.trans (le_of_eq ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-! ### Deletion of the record -/

theorem mean_record : D.mean (fun y => D.record Z (some (D.S y))) = 0 := by
  have h1 : (fun y => D.record Z (some (D.S y))) = fun y => (Z y - D.mean Z) - D.residual Z y := by
    funext y
    show D.record Z (some (D.S y)) = Z y - D.mean Z - (Z y - D.mean Z - D.record Z (some (D.S y)))
    abel
  rw [h1, D.mean_sub, D.mean_sub, D.mean_const, D.mean_residual, sub_self, sub_zero]

/-- Item 5 of Theorem 649. -/
theorem deletion_le [CompleteSpace E] {G : C → 𝒵 → E} (f : S₀ → C → E) {Ω : Set 𝒵} (hΩ : IsOpen Ω)
    (hG : ∀ c, ContDiffOn ℝ 2 (G c) Ω) {K : C → ℝ}
    (hseg : ∀ x s, ∀ τ ∈ Set.Icc (0 : ℝ) 1, D.mean Z + D.residual Z x + τ • D.record Z (some s) ∈ Ω)
    (hK : ∀ c x s, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (G c)) (D.mean Z + D.residual Z x + τ • D.record Z (some s))
        (D.record Z (some s)) (D.record Z (some s))‖ ≤ K c * ‖D.record Z (some s)‖ ^ 2) :
    D.rho (D.response G Z) none ≤ D.individualError G Z f +
      1 / 2 * D.cnorm K * ∑ x, D.μ x * ‖D.record Z (some (D.S x))‖ ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ x, D.μ x * ‖D.record Z (some (D.S x))‖ ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ sum_nonneg fun x _ => mul_nonneg (D.μ_pos x).le (sq_nonneg _)
  obtain ⟨U, hU⟩ : ∃ U : X → C → E, U = fun x c => ∑ y, D.μ y • (G c (D.mixedState Z x y) - f (D.S y) c) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : X → C → E, T = fun x c => D.mean (fun y => G c (D.mixedState Z x y)) -
    G c (D.mean Z + D.residual Z x) := ⟨_, rfl⟩
  have hU1 : D.tnorm U ≤ D.individualError G Z f := by
    refine price_le_of_sq_le (D.pairNorm_nonneg _) ?_
    unfold individualError
    rw [pairNorm_sq, tnorm_sq]
    refine sum_le_sum fun x _ => ?_
    have h1 : ∀ c, ‖U x c‖ ^ 2 ≤ ∑ y, D.μ y * ‖G c (D.mixedState Z x y) - f (D.S y) c‖ ^ 2 := by
      intro c
      have h2 := weighted_sum_sq_le univ D.μ (fun y _ => (D.μ_pos y).le)
        fun y => G c (D.mixedState Z x y) - f (D.S y) c
      rw [D.μ_sum, one_mul] at h2
      rw [hU]
      exact h2
    have h3 : ∑ c, D.μ x * D.ν c * ‖U x c‖ ^ 2 ≤
        ∑ c, D.μ x * D.ν c * ∑ y, D.μ y * ‖G c (D.mixedState Z x y) - f (D.S y) c‖ ^ 2 :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h1 c) (mul_nonneg (D.μ_pos x).le (D.ν_pos c).le)
    refine h3.trans (le_of_eq ?_)
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => by ring
  have hT1 : D.tnorm T ≤ D.cnorm (fun c => 1 / 2 * K c) * Real.sqrt (∑ x, D.μ x * M ^ 2) := by
    refine D.tnorm_le_product (m := fun _ => M) fun x c => ?_
    have h1 : T x c = ∑ y, D.μ y • (G c (D.mean Z + D.residual Z x + D.record Z (some (D.S y))) -
        G c (D.mean Z + D.residual Z x) -
          fderiv ℝ (G c) (D.mean Z + D.residual Z x) (D.record Z (some (D.S y)))) := by
      have h2 : ∑ y, D.μ y • fderiv ℝ (G c) (D.mean Z + D.residual Z x) (D.record Z (some (D.S y))) = 0 := by
        have h3 := congrArg (fderiv ℝ (G c) (D.mean Z + D.residual Z x)) (D.mean_record Z)
        rw [map_zero] at h3
        simp only [mean, map_sum, map_smul] at h3
        exact h3
      simp only [smul_sub, sum_sub_distrib]
      rw [h2, sub_zero, ← sum_smul, D.μ_sum, one_smul, hT]
      show D.mean (fun y => G c (D.mixedState Z x y)) - _ = _
      unfold mean
      refine congrArg (· - _) (sum_congr rfl fun y _ => ?_)
      refine congrArg (fun z => D.μ y • G c z) ?_
      show D.mean Z + D.record Z (some (D.S y)) + D.residual Z x =
        D.mean Z + D.residual Z x + D.record Z (some (D.S y))
      abel
    rw [h1, hM, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (D.μ_pos y)]
    have h4 := second_remainder hΩ (hG c) (hseg x (D.S y)) (hK c x (D.S y))
    have h5 := mul_le_mul_of_nonneg_left h4 (D.μ_pos y).le
    refine h5.trans (le_of_eq (by ring))
  have hT2 : D.cnorm (fun c => 1 / 2 * K c) * Real.sqrt (∑ x, D.μ x * M ^ 2) = 1 / 2 * D.cnorm K * M := by
    rw [← sum_mul, D.μ_sum, one_mul, Real.sqrt_sq hM0, D.cnorm_mul (by norm_num)]
  rw [hT2] at hT1
  have hW : D.response G Z none = fun x c => (U x c + -T x c) + D.mean (fun y => f (D.S y) c) := by
    funext x c
    show G c (D.substituted Z none x) = _
    rw [D.substituted_none, hU, hT]
    show _ = (∑ y, D.μ y • (G c (D.mixedState Z x y) - f (D.S y) c) + -(_ - _)) + _
    simp only [smul_sub, sum_sub_distrib, mean]
    abel
  have hQ : D.Q (D.response G Z none) = D.Q (U - T) := by
    rw [hW, D.Q_add (fun x c => U x c + -T x c) fun _ c => D.mean fun y => f (D.S y) c, D.Q_context, add_zero]
    refine congrArg D.Q (funext fun x => funext fun c => ?_)
    exact (sub_eq_add_neg _ _).symm
  unfold rho
  rw [hQ, ← hM]
  have h6 := D.tnorm_Q_le (U - T)
  have h7 := D.tnorm_sub_le U T
  linarith

/-! ### The tangent approximation by blocks -/

section Tangent
variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] (Y : X → PiLp 2 V)

theorem blockSpread_sq (i : ι) : D.blockSpread Y i ^ 2 = ∑ x, D.μ x * ‖(Y x - D.mean Y) i‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (D.μ_pos x).le (sq_nonneg _))

/-- The second moment of a block splits into the moments of the record and of the residual, and it is the same
for the mixed states. -/
theorem block_moment (i : ι) :
    D.blockSpread Y i ^ 2 = ∑ s, D.mass s * ‖D.record Y (some s) i‖ ^ 2 +
        ∑ x, D.μ x * ‖D.residual Y x i‖ ^ 2 ∧
      ∑ x, D.μ x * ∑ y, D.μ y * ‖(D.mixedState Y x y - D.mean Y) i‖ ^ 2 = D.blockSpread Y i ^ 2 := by
  have h := D.moment_same Y (fun s => D.record Y (some s) i) (groupCoord i)
  have h1 : D.blockSpread Y i ^ 2 =
      ∑ s, D.mass s * ∑ x, D.classWeight s x * ‖D.record Y (some s) i + groupCoord i (D.residual Y x)‖ ^ 2 := by
    rw [blockSpread_sq, ← D.sum_natural (fun s r => ‖D.record Y (some s) i + groupCoord i r‖ ^ 2) (D.residual Y)]
    refine sum_congr rfl fun x _ => ?_
    have h2 : Y x - D.mean Y = D.record Y (some (D.S x)) + D.residual Y x := by
      show _ = D.record Y (some (D.S x)) + (Y x - D.mean Y - D.record Y (some (D.S x)))
      abel
    rw [h2]
    rfl
  have h3 : D.blockSpread Y i ^ 2 = ∑ s, D.mass s * ‖D.record Y (some s) i‖ ^ 2 +
      ∑ x, D.μ x * ‖D.residual Y x i‖ ^ 2 := h1.trans h.2
  refine ⟨h3, ?_⟩
  rw [h3]
  refine Eq.trans ?_ h.1
  have h4 : ∀ x, ∑ y, D.μ y * ‖(D.mixedState Y x y - D.mean Y) i‖ ^ 2 =
      ∑ s, D.mass s * ‖D.record Y (some s) i + groupCoord i (D.residual Y x)‖ ^ 2 := by
    intro x
    rw [← D.sum_class_function fun s => ‖D.record Y (some s) i + groupCoord i (D.residual Y x)‖ ^ 2]
    refine sum_congr rfl fun y _ => ?_
    have h5 : D.mixedState Y x y - D.mean Y = D.record Y (some (D.S y)) + D.residual Y x := by
      show D.mean Y + D.record Y (some (D.S y)) + D.residual Y x - D.mean Y = _
      abel
    rw [h5]
    rfl
  rw [sum_congr rfl fun x _ => by rw [h4 x]]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring

theorem leastMass_pos : 0 < ⨅ x, D.μ x := by
  haveI := D.nonempty_X
  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite (f := D.μ)
  rw [← hx]
  exact D.μ_pos x

theorem leastMass_le (x : X) : ⨅ x, D.μ x ≤ D.μ x := ciInf_le (Set.finite_range D.μ).bddBelow x

/-- One value through the second moment and the least mass. -/
theorem value_le_of_moment {a S m : ℝ} (hS : 0 ≤ S) (hm : ⨅ x, D.μ x ≤ m) (h : m * a ^ 2 ≤ S ^ 2) :
    a ≤ S / Real.sqrt (⨅ x, D.μ x) := by
  have h0 := D.leastMass_pos
  have hr := Real.sqrt_pos.2 h0
  refine price_le_of_sq_le (div_nonneg hS hr.le) ?_
  rw [div_pow, Real.sq_sqrt h0.le, le_div_iff₀ h0, mul_comm]
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg a)).trans h

theorem natural_block_le (i : ι) (x : X) :
    ‖(Y x - D.mean Y) i‖ ≤ D.blockSpread Y i / Real.sqrt (⨅ x, D.μ x) := by
  refine D.value_le_of_moment (Real.sqrt_nonneg _) (D.leastMass_le x) ?_
  rw [blockSpread_sq]
  exact single_le_sum (f := fun x => D.μ x * ‖(Y x - D.mean Y) i‖ ^ 2)
    (fun x _ => mul_nonneg (D.μ_pos x).le (sq_nonneg _)) (mem_univ x)

theorem leastMass_le_mass (s : S₀) : ⨅ x, D.μ x ≤ D.mass s := by
  classical
  obtain ⟨x, rfl⟩ := D.onto s
  refine (D.leastMass_le x).trans ?_
  unfold mass valueMass
  exact single_le_sum (fun y _ => (D.μ_pos y).le) (mem_filter.2 ⟨mem_univ x, rfl⟩)

theorem mixed_block_le (i : ι) (x y : X) :
    ‖(D.mixedState Y x y - D.mean Y) i‖ ≤ 2 * D.blockSpread Y i / Real.sqrt (⨅ x, D.μ x) := by
  have h := (D.block_moment Y i).1
  have h1 : 0 ≤ ∑ s, D.mass s * ‖D.record Y (some s) i‖ ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (D.mass_pos s).le (sq_nonneg _)
  have h2 : 0 ≤ ∑ x, D.μ x * ‖D.residual Y x i‖ ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (D.μ_pos x).le (sq_nonneg _)
  have h3 : ‖D.record Y (some (D.S y)) i‖ ≤ D.blockSpread Y i / Real.sqrt (⨅ x, D.μ x) := by
    refine D.value_le_of_moment (Real.sqrt_nonneg _) (D.leastMass_le_mass (D.S y)) ?_
    have h4 : D.mass (D.S y) * ‖D.record Y (some (D.S y)) i‖ ^ 2 ≤ ∑ s, D.mass s * ‖D.record Y (some s) i‖ ^ 2 :=
      single_le_sum (f := fun s => D.mass s * ‖D.record Y (some s) i‖ ^ 2)
        (fun s _ => mul_nonneg (D.mass_pos s).le (sq_nonneg _)) (mem_univ (D.S y))
    linarith
  have h5 : ‖D.residual Y x i‖ ≤ D.blockSpread Y i / Real.sqrt (⨅ x, D.μ x) := by
    refine D.value_le_of_moment (Real.sqrt_nonneg _) (D.leastMass_le x) ?_
    have h4 : D.μ x * ‖D.residual Y x i‖ ^ 2 ≤ ∑ x, D.μ x * ‖D.residual Y x i‖ ^ 2 :=
      single_le_sum (f := fun x => D.μ x * ‖D.residual Y x i‖ ^ 2)
        (fun x _ => mul_nonneg (D.μ_pos x).le (sq_nonneg _)) (mem_univ x)
    linarith
  have h6 : (D.mixedState Y x y - D.mean Y) i = D.record Y (some (D.S y)) i + D.residual Y x i := by
    have h7 : D.mixedState Y x y - D.mean Y = D.record Y (some (D.S y)) + D.residual Y x := by
      show D.mean Y + D.record Y (some (D.S y)) + D.residual Y x - D.mean Y = _
      abel
    rw [h7]
    rfl
  rw [h6, mul_div_assoc]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The bound `N = B₀` of Lemma 648 for a remainder that is quadratic in the increments of the blocks. -/
theorem natural_le_tangentBound {e : X → C → E} {K : ι → ι → C → ℝ} (hK : ∀ i j c, 0 ≤ K i j c)
    (he : ∀ x c, ‖e x c‖ ≤
      (∑ i, ∑ j, K i j c * (‖(Y x - D.mean Y) i‖ * ‖(Y x - D.mean Y) j‖)) / 2) :
    D.tnorm e ≤ D.tangentBound Y K := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (⨅ x, D.μ x) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ Real.sqrt_nonneg _
  unfold tangentBound
  rw [← hρ]
  refine D.tnorm_le_columns (by positivity) fun c => ?_
  refine (block_remainder (fun x => (D.μ_pos x).le) (n := fun x i => ‖(Y x - D.mean Y) i‖)
    (m := fun i => D.blockSpread Y i / ρ) (S := D.blockSpread Y) (K := fun i j => K i j c)
    (fun _ _ => norm_nonneg _) (fun x i => by rw [hρ]; exact D.natural_block_le Y i x)
    (fun i => Real.sqrt_nonneg _) (fun i => (D.blockSpread_sq Y i).ge) (fun i j => hK i j c)
    (fun x => he x c) D.nonempty_X).trans (le_of_eq ?_)
  have e1 : ∀ i j, K i j c * (D.blockSpread Y i / ρ * D.blockSpread Y j) =
      ρ⁻¹ * (K i j c * (D.blockSpread Y i * D.blockSpread Y j)) := fun i j => by
    rw [div_eq_mul_inv]
    ring
  simp only [e1, ← mul_sum]
  rw [one_div, mul_inv]
  ring

/-- The bound `M = 2 B₀` of Lemma 648. -/
theorem mixed_le_tangentBound {e : X → X → C → E} {K : ι → ι → C → ℝ} (hK : ∀ i j c, 0 ≤ K i j c)
    (he : ∀ x y c, ‖e x y c‖ ≤ (∑ i, ∑ j, K i j c *
      (‖(D.mixedState Y x y - D.mean Y) i‖ * ‖(D.mixedState Y x y - D.mean Y) j‖)) / 2) :
    D.pairNorm e ≤ 2 * D.tangentBound Y K := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt (⨅ x, D.μ x) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρ ▸ Real.sqrt_nonneg _
  unfold tangentBound
  rw [← hρ, ← mul_assoc]
  refine D.pairNorm_le_columns (by positivity) fun c => ?_
  have hP : Nonempty (X × X) := by
    obtain ⟨x⟩ := D.nonempty_X
    exact ⟨(x, x)⟩
  refine (block_remainder (p := fun q : X × X => D.μ q.1 * D.μ q.2)
    (fun q => mul_nonneg (D.μ_pos q.1).le (D.μ_pos q.2).le)
    (n := fun q i => ‖(D.mixedState Y q.1 q.2 - D.mean Y) i‖)
    (m := fun i => 2 * D.blockSpread Y i / ρ) (S := D.blockSpread Y) (K := fun i j => K i j c)
    (fun _ _ => norm_nonneg _) (fun q i => by rw [hρ]; exact D.mixed_block_le Y i q.1 q.2)
    (fun i => Real.sqrt_nonneg _) (fun i => ?_) (fun i j => hK i j c)
    (fun q => he q.1 q.2 c) hP).trans (le_of_eq ?_)
  · rw [← (D.block_moment Y i).2, Fintype.sum_prod_type]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun y _ => mul_assoc _ _ _
  · have e1 : ∀ i j, K i j c * (2 * D.blockSpread Y i / ρ * D.blockSpread Y j) =
        2 * ρ⁻¹ * (K i j c * (D.blockSpread Y i * D.blockSpread Y j)) := fun i j => by
      rw [div_eq_mul_inv]
      ring
    simp only [e1, ← mul_sum]
    rw [one_div, mul_inv]
    ring

variable [DecidableEq ι]

/-- The remainder of the tangent approximation at the mean state. -/
theorem tangent_remainder [CompleteSpace E] {g : PiLp 2 V → E} {Ω : Set (PiLp 2 V)} (hΩ : IsOpen Ω)
    (hg : ContDiffOn ℝ 2 g Ω) {K : ι → ι → ℝ} {z₀ z : PiLp 2 V}
    (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, z₀ + τ • (z - z₀) ∈ Ω)
    (hK : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i j (a : V i) (b : V j),
      ‖fderiv ℝ (fderiv ℝ g) (z₀ + τ • (z - z₀)) (blockEmbed i a) (blockEmbed j b)‖ ≤ K i j * ‖a‖ * ‖b‖) :
    ‖g z - (g z₀ + fderiv ℝ g z₀ (z - z₀))‖ ≤
      (∑ i, ∑ j, K i j * (‖(z - z₀) i‖ * ‖(z - z₀) j‖)) / 2 := by
  have h1 := second_remainder hΩ hg hseg fun τ hτ => block_form_le _ (hK τ hτ) (z - z₀)
  rw [add_sub_cancel] at h1
  rwa [← sub_sub]

end Tangent
end Contrasts
end
end LTIntRelease.LTInt.Ch6
