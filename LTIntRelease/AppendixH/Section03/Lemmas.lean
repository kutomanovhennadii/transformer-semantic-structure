/- Section H.3 (Conditional quantitative estimate): the bounds of Proposition 849, the law of the removed cache and the
transport distance of Proposition 850, with the helper lemmas. -/
import LTIntRelease.AppendixH.Section02.Lemmas
import LTIntRelease.Chapter06.Section07.Lemmas.Transport
import LTIntRelease.Chapter07.Core.CacheFactor

namespace LTIntRelease.LTInt.AppH
open Finset Ch6
open LTIntRelease.LTInt.P05 (FiniteCoupling)
open scoped Nat
noncomputable section
universe u v w

section Moments
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The remainder `r_m = e^{a₀} a₀^{m+1} / (m+1)!`. -/
def taylorRemainder (a : ℝ) (m : ℕ) : ℝ := Real.exp a * a ^ (m + 1) / (m + 1)!

/-- The bound `U_m` of Proposition 849. -/
def scalarBound {n : ℕ} (k k' : Fin n → K) (Q₀ a : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), Q₀ ^ j / j ! * ‖(n : ℝ)⁻¹ • scalarMoment k j - (n : ℝ)⁻¹ • scalarMoment k' j‖ +
    2 * taylorRemainder a m

/-- The bound `W_m` of Proposition 849. -/
def vectorBound {n : ℕ} (k k' : Fin n → K) (v v' : Fin n → E) (Q₀ V a : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), Q₀ ^ j / j ! * ‖(n : ℝ)⁻¹ • vectorMoment k v j - (n : ℝ)⁻¹ • vectorMoment k' v' j‖ +
    2 * V * taylorRemainder a m

/-- The remainder of the exponential series. -/
theorem exp_remainder {x a : ℝ} (hx : |x| ≤ a) (m : ℕ) :
    |Real.exp x - ∑ j ∈ range (m + 1), x ^ j / j !| ≤ taylorRemainder a m := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx
  have hs : ∀ y : ℝ, HasSum (fun j : ℕ => y ^ j / j !) (Real.exp y) := fun y => by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ y
  have h1 : HasSum (fun j : ℕ => x ^ (j + (m + 1)) / (j + (m + 1))!)
      (Real.exp x - ∑ j ∈ range (m + 1), x ^ j / j !) := (hasSum_nat_add_iff' (m + 1)).2 (hs x)
  have h2 : HasSum (fun j : ℕ => a ^ (m + 1) / (m + 1)! * (a ^ j / j !)) (a ^ (m + 1) / (m + 1)! * Real.exp a) :=
    (hs a).mul_left _
  have h3 := h1.norm_le_of_bounded h2 fun j => by
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, div_mul_div_comm]
    have h4 : |x| ^ (j + (m + 1)) ≤ a ^ (m + 1) * a ^ j := by
      rw [pow_add, mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx _) (pow_le_pow_left₀ (abs_nonneg x) hx _)
        (by positivity) (by positivity)
    have h5 : ((m + 1)! : ℝ) * j ! ≤ (j + (m + 1))! := by
      have h6 := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (m + 1) j)
      rw [add_comm j]
      exact_mod_cast h6
    exact div_le_div₀ (by positivity) h4 (by positivity) h5
  rw [Real.norm_eq_abs] at h3
  refine h3.trans (le_of_eq ?_)
  unfold taylorRemainder
  ring

theorem cacheN_eq {n : ℕ} (k : Fin n → K) (v : Fin n → E) (q : K) :
    cacheN (valueMeasure k v) q = ∑ i, Real.exp (inner (𝕜 := ℝ) q (k i)) • v i := by
  classical
  have hs : (valueMeasure k v).support ⊆ univ.image k := by
    intro κ hκ
    by_contra hn
    exact Finsupp.mem_support_iff.1 hκ (valueMeasure_outside k v fun i h =>
      hn (h ▸ mem_image_of_mem k (mem_univ i)))
  rw [sum_valueMeasure k v (univ.image k) (fun i => mem_image_of_mem k (mem_univ i)) fun κ =>
    Real.exp (inner (𝕜 := ℝ) q κ)]
  exact Finsupp.sum_of_support_subset _ hs _ fun κ _ => smul_zero _

theorem cacheD_eq {n : ℕ} (k : Fin n → K) (q : K) :
    cacheD (cacheMeasure k) q = ∑ i, Real.exp (inner (𝕜 := ℝ) q (k i)) := by
  have h := cacheN_eq k (fun _ => (1 : ℝ)) q
  simp only [smul_eq_mul, mul_one] at h
  exact h

theorem vectorMoment_one {n : ℕ} (k : Fin n → K) (j : ℕ) : vectorMoment k (fun _ => (1 : ℝ)) j = scalarMoment k j := by
  unfold vectorMoment scalarMoment
  refine sum_congr rfl fun i _ => ContinuousMultilinearMap.ext fun q => ?_
  show tensorForm j (k i) q • (1 : ℝ) = _
  rw [smul_eq_mul, mul_one]

/-- The normalized numerator differs from its expansion of order `m` by at most `V r_m`. -/
theorem expansion {n : ℕ} (hn : 0 < n) {k : Fin n → K} {v : Fin n → E} {Q₀ K₀ V : ℝ} (hQ₀ : 0 ≤ Q₀)
    (hk : ∀ i, ‖k i‖ ≤ K₀) (hv : ∀ i, ‖v i‖ ≤ V) {q : K} (hq : ‖q‖ ≤ Q₀) (m : ℕ) :
    ‖(n : ℝ)⁻¹ • cacheN (valueMeasure k v) q -
      ∑ j ∈ range (m + 1), (j ! : ℝ)⁻¹ • ((n : ℝ)⁻¹ • vectorMoment k v j) (fun _ => q)‖ ≤
        V * taylorRemainder (Q₀ * K₀) m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ j ∈ range (m + 1), (j ! : ℝ)⁻¹ • ((n : ℝ)⁻¹ • vectorMoment k v j) (fun _ => q) =
      (n : ℝ)⁻¹ • ∑ i, (∑ j ∈ range (m + 1), inner (𝕜 := ℝ) q (k i) ^ j / j !) • v i := by
    have h2 : ∀ i, (∑ j ∈ range (m + 1), inner (𝕜 := ℝ) q (k i) ^ j / (j ! : ℝ)) • v i =
        ∑ j ∈ range (m + 1), (inner (𝕜 := ℝ) q (k i) ^ j / (j ! : ℝ)) • v i := fun i => sum_smul
    rw [sum_congr rfl fun i _ => h2 i, sum_comm, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [ContinuousMultilinearMap.smul_apply, vectorMoment_diag, smul_comm, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul, real_inner_comm q (k i), div_eq_inv_mul]
  rw [h1, cacheN_eq, ← smul_sub, ← sum_sub_distrib, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn']
  have h2 : ‖∑ i, (Real.exp (inner (𝕜 := ℝ) q (k i)) • v i -
      (∑ j ∈ range (m + 1), inner (𝕜 := ℝ) q (k i) ^ j / (j ! : ℝ)) • v i)‖ ≤
        ∑ _i : Fin n, V * taylorRemainder (Q₀ * K₀) m := by
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    have h3 : |inner (𝕜 := ℝ) q (k i)| ≤ Q₀ * K₀ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hq (hk i) (norm_nonneg _) hQ₀)
    exact mul_le_mul (hv i) (exp_remainder h3 m) (abs_nonneg _) ((norm_nonneg _).trans (hv i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * (V * taylorRemainder (Q₀ * K₀) m)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hn'.le)
    _ = V * taylorRemainder (Q₀ * K₀) m := by rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]

/-- The difference of the normalized numerators. -/
theorem numerator_difference {n : ℕ} (hn : 0 < n) {k k' : Fin n → K} {v v' : Fin n → E} {Q₀ K₀ V : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hk : ∀ i, ‖k i‖ ≤ K₀) (hk' : ∀ i, ‖k' i‖ ≤ K₀) (hv : ∀ i, ‖v i‖ ≤ V) (hv' : ∀ i, ‖v' i‖ ≤ V)
    {q : K} (hq : ‖q‖ ≤ Q₀) (m : ℕ) :
    ‖(n : ℝ)⁻¹ • cacheN (valueMeasure k v) q - (n : ℝ)⁻¹ • cacheN (valueMeasure k' v') q‖ ≤
      vectorBound k k' v v' Q₀ V (Q₀ * K₀) m := by
  have h1 := expansion hn hQ₀ hk hv hq m
  have h2 := expansion hn hQ₀ hk' hv' hq m
  have h3 : ‖∑ j ∈ range (m + 1), (j ! : ℝ)⁻¹ • ((n : ℝ)⁻¹ • vectorMoment k v j) (fun _ => q) -
      ∑ j ∈ range (m + 1), (j ! : ℝ)⁻¹ • ((n : ℝ)⁻¹ • vectorMoment k' v' j) (fun _ => q)‖ ≤
        ∑ j ∈ range (m + 1), Q₀ ^ j / j ! *
          ‖(n : ℝ)⁻¹ • vectorMoment k v j - (n : ℝ)⁻¹ • vectorMoment k' v' j‖ := by
    rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [← smul_sub, ← ContinuousMultilinearMap.sub_apply, norm_smul, norm_inv, Real.norm_eq_abs, Nat.abs_cast]
    have h4 := ((n : ℝ)⁻¹ • vectorMoment k v j - (n : ℝ)⁻¹ • vectorMoment k' v' j).le_opNorm fun _ => q
    rw [prod_const, card_univ, Fintype.card_fin] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq j) (norm_nonneg _))
    calc _ ≤ (j ! : ℝ)⁻¹ * (‖(n : ℝ)⁻¹ • vectorMoment k v j - (n : ℝ)⁻¹ • vectorMoment k' v' j‖ * Q₀ ^ j) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  unfold vectorBound
  generalize ∑ j ∈ range (m + 1), (j ! : ℝ)⁻¹ • ((n : ℝ)⁻¹ • vectorMoment k v j) (fun _ => q) = p at h1 h3
  generalize ∑ j ∈ range (m + 1), (j ! : ℝ)⁻¹ • ((n : ℝ)⁻¹ • vectorMoment k' v' j) (fun _ => q) = p' at h2 h3
  generalize (n : ℝ)⁻¹ • cacheN (valueMeasure k v) q = z at h1 ⊢
  generalize (n : ℝ)⁻¹ • cacheN (valueMeasure k' v') q = z' at h2 ⊢
  have e : z - z' = (z - p) + (p - p') - (z' - p') := by abel
  rw [e]
  have h6 := norm_sub_le (z - p + (p - p')) (z' - p')
  have h7 := norm_add_le (z - p) (p - p')
  linarith

end Moments

/-! ### Successive replacement of the caches of the layers -/

section Layers
variable {L : ℕ} {𝒦 : Fin L → Type w}

/-- The mixed state in which the caches of the first `m` layers are taken from `b` and the others from `a`. -/
def hybrid (a b : ∀ l, 𝒦 l) (m : ℕ) : ∀ l, 𝒦 l := fun l => if (l : ℕ) < m then b l else a l

theorem hybrid_zero (a b : ∀ l, 𝒦 l) : hybrid a b 0 = a := funext fun _ => if_neg (Nat.not_lt_zero _)

theorem hybrid_last (a b : ∀ l, 𝒦 l) : hybrid a b L = b := funext fun l => if_pos l.2

theorem hybrid_self (a b : ∀ l, 𝒦 l) (l : Fin L) : Function.update (hybrid a b l) l (a l) = hybrid a b l := by
  have h : hybrid a b l l = a l := if_neg (lt_irrefl _)
  rw [← h, Function.update_eq_self]

theorem hybrid_succ (a b : ∀ l, 𝒦 l) (l : Fin L) :
    Function.update (hybrid a b l) l (b l) = hybrid a b ((l : ℕ) + 1) := by
  funext j
  by_cases h : j = l
  · subst h
    rw [Function.update_self]
    exact (if_pos (Nat.lt_succ_self _)).symm
  · rw [Function.update_of_ne h]
    have h1 : (j : ℕ) ≠ l := fun h' => h (Fin.ext h')
    unfold hybrid
    by_cases h2 : (j : ℕ) < l
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- The telescoping estimate over the layers. -/
theorem telescoping {E : Type*} [NormedAddCommGroup E] (F : (∀ l, 𝒦 l) → E) (a b : ∀ l, 𝒦 l) (e : Fin L → ℝ)
    (h : ∀ l : Fin L, ‖F (Function.update (hybrid a b l) l (a l)) - F (Function.update (hybrid a b l) l (b l))‖ ≤ e l) :
    ‖F a - F b‖ ≤ ∑ l, e l := by
  have h1 := dist_le_range_sum_dist (fun m => F (hybrid a b m)) L
  simp only [hybrid_zero, hybrid_last] at h1
  rw [dist_eq_norm, Finset.sum_range] at h1
  refine h1.trans (sum_le_sum fun l _ => ?_)
  have h2 := h l
  rw [hybrid_self, hybrid_succ] at h2
  rw [dist_eq_norm]
  exact h2

end Layers

/-! ### The transport distance of the conditional laws and the contrast -/

section Transport
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀) {𝒵 : Type w}
  [NormedAddCommGroup 𝒵]

/-- The distance `d_c(s, t)`: the infimum of the mean cost over the couplings of the laws `λ_s`, `λ_t` of the removed
cache. -/
def lawDistance (R : X → 𝒵) (cost : 𝒵 → 𝒵 → ℝ) (s t : S₀) : ℝ :=
  sInf (Set.range fun γ : FiniteCoupling (D.classLaw R s) (D.classLaw R t) => ∑ i, ∑ j, γ.mass i j * cost i j)

/-- The mean square `E[d_c(s,t)²]` over the contexts and two independent values. -/
def meanSquareDistance (R : X → 𝒵) (cost : C → 𝒵 → 𝒵 → ℝ) : ℝ :=
  ∑ c, D.ν c * ∑ s, ∑ t, D.mass s * D.mass t * lawDistance D R (cost c) s t ^ 2

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem class_mean_distance {R : X → 𝒵} {cost : 𝒵 → 𝒵 → ℝ} {g : 𝒵 → E}
    (h : ∀ x y, ‖g (R x) - g (R y)‖ ≤ cost (R x) (R y)) (s t : S₀) :
    ‖D.classMean (fun x => g (R x)) s - D.classMean (fun x => g (R x)) t‖ ≤ lawDistance D R cost s t := by
  have hm : ∀ s, D.classMean (fun x => g (R x)) s = ∑ d : lawSupport R, D.classLaw R s d • g d := fun s => by
    rw [D.classMean_eq]
    exact (law_integral (D.classWeight s) R g).symm
  have hne : Nonempty (FiniteCoupling (D.classLaw R s) (D.classLaw R t)) :=
    ⟨P05.productCoupling _ _ (fun i => law_nonneg (D.classWeight_nonneg s) R i)
      (fun i => law_nonneg (D.classWeight_nonneg t) R i) ((law_sum _ R).trans (D.classWeight_sum s))
      ((law_sum _ R).trans (D.classWeight_sum t))⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨γ, rfl⟩
  have h1 : ∑ d : lawSupport R, D.classLaw R s d • g d = ∑ i, ∑ j, γ.mass i j • g i := by
    refine sum_congr rfl fun i _ => ?_
    rw [← γ.left i, sum_smul]
  have h2 : ∑ d : lawSupport R, D.classLaw R t d • g d = ∑ i, ∑ j, γ.mass i j • g j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← γ.right j, sum_smul]
  rw [hm, hm, h1, h2, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (γ.nonneg i j)]
  refine mul_le_mul_of_nonneg_left ?_ (γ.nonneg i j)
  obtain ⟨x, hx⟩ := of_lawSupport i
  obtain ⟨y, hy⟩ := of_lawSupport j
  rw [← hx, ← hy]
  exact h x y

/-- The contrast is bounded by half the mean squared difference of the conditional means. -/
theorem contrast_le_pairs {r : ℕ} (H : SemanticSpace D.μ D.S r) (Y : X → C → E) :
    D.tnorm (H.Q D.ν Y) ^ 2 ≤ 1 / 2 * ∑ c, D.ν c * ∑ s, ∑ t, D.mass s * D.mass t *
      ‖D.classMean (fun y => Y y c) s - D.classMean (fun y => Y y c) t‖ ^ 2 := by
  let P : X → C → E := fun x c => D.PU (fun y => Y y c) x
  have h1 : D.Q Y = D.project .C P := funext fun x => funext fun c => D.Q_PC Y x c
  have h2 : D.tnorm (H.Q D.ν Y) ≤ D.tnorm P := by
    refine (D.tnorm_HQ_le H Y).trans ?_
    rw [h1]
    exact D.tnorm_projectC_le P
  refine (pow_le_pow_left₀ (D.tnorm_nonneg _) h2 2).trans (le_of_eq ?_)
  rw [D.tnorm_sq, sum_comm, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  let A : S₀ → E := fun s => D.classMean (fun y => Y y c) s - D.mean fun y => Y y c
  have h3 : ∑ s, D.mass s • A s = 0 := by
    have h4 : ∀ s, D.mass s • A s = D.mass s • D.classMean (fun y => Y y c) s - D.mass s • D.mean fun y => Y y c :=
      fun s => smul_sub _ _ _
    rw [sum_congr rfl fun s _ => h4 s, sum_sub_distrib, ← D.mean_eq_classes, ← sum_smul, D.mass_sum, one_smul,
      sub_self]
  have h4 := joint_gap_pair_mu D.mass_sum A h3
  have h5 : ∑ x, D.μ x * D.ν c * ‖P x c‖ ^ 2 = D.ν c * ∑ s, D.mass s * ‖A s‖ ^ 2 := by
    rw [← D.sum_class_function fun s => ‖A s‖ ^ 2, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    show D.μ x * D.ν c * ‖A (D.S x)‖ ^ 2 = _
    ring
  have h6 : ∀ s t, A s - A t = D.classMean (fun y => Y y c) s - D.classMean (fun y => Y y c) t :=
    fun s t => sub_sub_sub_cancel_right _ _ _
  simp only [h6] at h4
  rw [h5, h4]
  ring

theorem HQ_sub {r : ℕ} (H : SemanticSpace D.μ D.S r) (U V : X → C → E) :
    H.Q D.ν (U - V) = H.Q D.ν U - H.Q D.ν V := by
  funext x c
  have h := D.HQ_add H (U - V) V x c
  have e : (fun x c => (U - V) x c + V x c) = U := funext fun x => funext fun c => sub_add_cancel (U x c) (V x c)
  rw [e] at h
  show _ = H.Q D.ν U x c - H.Q D.ν V x c
  rw [h, add_sub_cancel_right]

end Transport

end
end LTIntRelease.LTInt.AppH
