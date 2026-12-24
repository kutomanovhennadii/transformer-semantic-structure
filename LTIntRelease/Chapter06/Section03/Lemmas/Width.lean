/- Lemmas for Section 6.3 of the paper: the width of a two-factor interface (Proposition 594), the cost of
acquisition of a product (Proposition 595), the tables of class averages (Proposition 597). -/
import LTIntRelease.Chapter06.Section03.Lemmas.Contributions

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Support
noncomputable section

/-! ### Rank factorization -/

/-- A matrix `T` factors through `T.rank` coordinates: `C L T = T`. -/
theorem rank_factorization {I N : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (T : Matrix I N ℝ) :
    ∃ (C : Matrix I (Fin T.rank) ℝ) (L : Matrix (Fin T.rank) I ℝ), C * (L * T) = T := by
  let R : Submodule ℝ (I → ℝ) := LinearMap.range T.mulVecLin
  let b : Basis (Fin T.rank) ℝ R := Module.finBasis ℝ R
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun : R →ₗ[ℝ] (Fin T.rank → ℝ))
  refine ⟨Matrix.of fun i j => (b j : I → ℝ) i, LinearMap.toMatrix' g, ?_⟩
  refine Matrix.ext_of_mulVec_single fun n => ?_
  obtain ⟨x, hx⟩ : ∃ x : N → ℝ, x = Pi.single n 1 := ⟨_, rfl⟩
  rw [← hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hmem : T.mulVec x ∈ R := ⟨x, rfl⟩
  have h1 : (LinearMap.toMatrix' g).mulVec (T.mulVec x) = b.equivFun ⟨T.mulVec x, hmem⟩ := by
    have h2 : (LinearMap.toMatrix' g).mulVec (T.mulVec x) = g (T.mulVec x) := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rw [h2]
    exact LinearMap.congr_fun hg ⟨T.mulVec x, hmem⟩
  rw [h1]
  have h3 := congrArg (Subtype.val) (b.sum_equivFun ⟨T.mulVec x, hmem⟩)
  rw [Submodule.coe_sum] at h3
  refine Eq.trans ?_ h3
  funext i
  rw [Finset.sum_apply]
  show ∑ j, (b j : I → ℝ) i * b.equivFun ⟨T.mulVec x, hmem⟩ j =
    ∑ j, b.equivFun ⟨T.mulVec x, hmem⟩ j * (b j : I → ℝ) i
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Embedding of a factorization in a larger number of coordinates; the remaining ones are free. -/
theorem embed_factors {I J : Type*} {k m : ℕ} (hkm : k ≤ m) (C : Matrix I (Fin k) ℝ)
    (B : Matrix (Fin k) J ℝ) :
    ∃ (O : Matrix I (Fin m) ℝ) (V : Matrix (Fin m) J ℝ), O * V = C * B ∧
      ∃ F : Finset (Fin m), F.card = m - k ∧ ∀ j ∈ F, FreeCoordinate O V j := by
  refine ⟨Matrix.of fun i j => if h : j.1 < k then C i ⟨j.1, h⟩ else 0,
    Matrix.of fun j l => if h : j.1 < k then B ⟨j.1, h⟩ l else 0, ?_, ?_⟩
  · ext i l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective (Fin.castLE hkm) (Fin.castLE_injective hkm) _ _ ?_ ?_
    · intro j hj
      have h : ¬ j.1 < k := fun h => hj ⟨⟨j.1, h⟩, rfl⟩
      show (if h : j.1 < k then C i ⟨j.1, h⟩ else 0) * _ = 0
      rw [dif_neg h, zero_mul]
    · intro j
      show C i j * B j l = (if h : (Fin.castLE hkm j).1 < k then C i ⟨(Fin.castLE hkm j).1, h⟩ else 0) *
        (if h : (Fin.castLE hkm j).1 < k then B ⟨(Fin.castLE hkm j).1, h⟩ l else 0)
      rw [dif_pos (show (Fin.castLE hkm j).1 < k from j.2),
        dif_pos (show (Fin.castLE hkm j).1 < k from j.2)]
      rfl
  · refine ⟨(univ.image (Fin.castLE hkm))ᶜ, ?_, fun j hj => ?_⟩
    · rw [Finset.card_compl, Finset.card_image_of_injective _ (Fin.castLE_injective hkm),
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · have h : ¬ j.1 < k := fun h =>
        (Finset.mem_compl.1 hj) (Finset.mem_image.2 ⟨⟨j.1, h⟩, Finset.mem_univ _, rfl⟩)
      refine ⟨fun i => ?_, fun l => ?_⟩
      · show (if h : j.1 < k then C i ⟨j.1, h⟩ else 0) = 0
        rw [dif_neg h]
      · show (if h : j.1 < k then B ⟨j.1, h⟩ l else 0) = 0
        rw [dif_neg h]

/-- The correction `t a bᵀ` written on a free coordinate by two factors of scale `√t`. -/
theorem free_coordinate_product {I J M : Type*} [Fintype M] [DecidableEq M] {O : Matrix I M ℝ}
    {V : Matrix M J ℝ} {j : M} (hj : FreeCoordinate O V j) (a : I → ℝ) (b : J → ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    (O + Matrix.of fun i j' => if j' = j then Real.sqrt t * a i else 0) *
        (V + Matrix.of fun j' l => if j' = j then Real.sqrt t * b l else 0) =
      O * V + t • Matrix.of fun i l => a i * b l := by
  ext i l
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ j', (O + Matrix.of fun i j' => if j' = j then Real.sqrt t * a i else 0) i j' *
      (V + Matrix.of fun j' l => if j' = j then Real.sqrt t * b l else 0) j' l =
      O i j' * V j' l + if j' = j then t * (a i * b l) else 0 := by
    intro j'
    show (O i j' + if j' = j then Real.sqrt t * a i else 0) *
      (V j' l + if j' = j then Real.sqrt t * b l else 0) = _
    by_cases h : j' = j
    · subst h
      rw [if_pos rfl, if_pos rfl, if_pos rfl, hj.1 i, hj.2 l]
      calc (0 + Real.sqrt t * a i) * (0 + Real.sqrt t * b l) =
          (Real.sqrt t * Real.sqrt t) * (a i * b l) := by ring
        _ = 0 * 0 + t * (a i * b l) := by rw [Real.mul_self_sqrt ht]; ring
    · rw [if_neg h, if_neg h, if_neg h]
      ring
  rw [Finset.sum_congr rfl fun j' _ => h1 j', Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ j)]
  rfl

/-- A direction with negative derivative strictly decreases a function for small steps. -/
theorem decrease_along {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} {x u : F} (hf : DifferentiableAt ℝ f x) (hu : ⟪gradient f x, u⟫_ℝ < 0) :
    ∃ t₀ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < t₀ → f (x + t • u) < f x := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h2 : HasDerivAt (fun t : ℝ => f (x + t • u)) ⟪gradient f x, u⟫_ℝ 0 := by
    have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact hf.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0 : ℝ) h1
    rw [grad_inner hf] at h4
    exact h4
  have h5 := h2.tendsto_slope_zero_right
  have h6 : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (f (x + (0 + t) • u) - f (x + (0 : ℝ) • u)) < 0 :=
    h5.eventually (gt_mem_nhds hu)
  obtain ⟨t₀, ht₀, h7⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h6
  refine ⟨t₀, ht₀, fun t h8 h9 => ?_⟩
  have h10 : t⁻¹ • (f (x + (0 + t) • u) - f (x + (0 : ℝ) • u)) < 0 := h7 ⟨h8, h9⟩
  rw [zero_add, zero_smul, add_zero, smul_eq_mul] at h10
  have h11 := neg_of_mul_neg_right h10 (inv_pos.2 h8).le
  linarith

/-! ### The cost of a product -/

/-- For `C B = t a bᵀ` with unit vectors `a`, `b` the sum of the squares of the entries is at least
`2 t`. -/
theorem product_cost {I J M : Type*} [Fintype I] [Fintype J] [Fintype M] {a : I → ℝ} {b : J → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ l, b l ^ 2 = 1) {t : ℝ} {C : Matrix I M ℝ} {B : Matrix M J ℝ}
    (h : C * B = t • Matrix.of fun i l => a i * b l) :
    2 * t ≤ ∑ i, ∑ j, C i j ^ 2 + ∑ j, ∑ l, B j l ^ 2 := by
  have h1 : ∑ j, (∑ i, a i * C i j) * ∑ l, B j l * b l = t := by
    calc ∑ j, (∑ i, a i * C i j) * ∑ l, B j l * b l
        = ∑ j, ∑ i, ∑ l, a i * (C i j * B j l) * b l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ i, ∑ l, ∑ j, a i * (C i j * B j l) * b l := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ l, t * (a i ^ 2 * b l ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          have h2 : ∑ j, C i j * B j l = t * (a i * b l) := by
            rw [← Matrix.mul_apply, h]
            rfl
          rw [← Finset.sum_mul, ← Finset.mul_sum, h2]
          ring
      _ = t := by
          simp only [← Finset.mul_sum]
          rw [hb]
          simp only [mul_one]
          rw [ha, mul_one]
  have h3 : ∀ j, 2 * ((∑ i, a i * C i j) * ∑ l, B j l * b l) ≤ ∑ i, C i j ^ 2 + ∑ l, B j l ^ 2 := by
    intro j
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ a (fun i => C i j)
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun l => B j l) b
    rw [ha, one_mul] at h4
    rw [hb, mul_one] at h5
    nlinarith [sq_nonneg ((∑ i, a i * C i j) - ∑ l, B j l * b l)]
  calc 2 * t = ∑ j, 2 * ((∑ i, a i * C i j) * ∑ l, B j l * b l) := by rw [← Finset.mul_sum, h1]
    _ ≤ ∑ j, (∑ i, C i j ^ 2 + ∑ l, B j l ^ 2) := Finset.sum_le_sum fun j _ => h3 j
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm

/-! ### The tables of class averages -/

section ClassTables
variable {ι I J S : Type*} [Fintype ι] [Fintype I] [Fintype J] [Fintype S] [DecidableEq S]

/-- `w_s`: the weight of the class. -/
def rowWeight (w : ι → ℝ) (s : ι → S) (c : S) : ℝ := ∑ x ∈ univ.filter (fun x => s x = c), w x

/-- `a_s`: the weighted average over the class. -/
def rowAverage (w : ι → ℝ) (s : ι → S) (a : ι → J → ℝ) (c : S) (j : J) : ℝ :=
  (∑ x ∈ univ.filter (fun x => s x = c), w x * a x j) / rowWeight w s c

/-- `H = (√w_s a_s)_s`: the table of weighted class averages. -/
def averageTable (w : ι → ℝ) (s : ι → S) (a : ι → J → ℝ) : Matrix J S ℝ :=
  Matrix.of fun j c => Real.sqrt (rowWeight w s c) * rowAverage w s a c j

/-- `v_a`: the within-class variance. -/
def withinVariance (w : ι → ℝ) (s : ι → S) (a : ι → J → ℝ) : ℝ :=
  ∑ x, w x * ∑ j, (a x j - rowAverage w s a (s x) j) ^ 2

variable {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x) {s : ι → S} (hs : ∀ c, 0 < rowWeight w s c)
include hw hs

/-- The remainder of the full gradient relative to the tables of class averages. -/
theorem average_remainder (d : ι → I → ℝ) (a : ι → J → ℝ) (i : I) (j : J) :
    ∑ x, w x * (d x i * a x j) =
      (averageTable w s d * (averageTable w s a).transpose) i j +
        ∑ x, w x * ((d x i - rowAverage w s d (s x) i) * (a x j - rowAverage w s a (s x) j)) := by
  have h1 : ∀ c, ∑ x ∈ univ.filter (fun x => s x = c), w x * (d x i * a x j) =
      rowWeight w s c * (rowAverage w s d c i * rowAverage w s a c j) +
        ∑ x ∈ univ.filter (fun x => s x = c),
          w x * ((d x i - rowAverage w s d (s x) i) * (a x j - rowAverage w s a (s x) j)) := by
    intro c
    have h := weighted_product (univ.filter (fun x => s x = c)) w (M := rowWeight w s c) rfl
      (LinearMap.mul ℝ ℝ) (fun x => d x i) (fun x => a x j) (f₀ := rowAverage w s d c i)
      (g₀ := rowAverage w s a c j)
      (by simp only [smul_eq_mul]; exact (mul_div_cancel₀ _ (hs c).ne').symm)
      (by simp only [smul_eq_mul]; exact (mul_div_cancel₀ _ (hs c).ne').symm)
    simp only [smul_eq_mul, LinearMap.mul_apply'] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  rw [← Finset.sum_fiberwise univ s (fun x => w x * (d x i * a x j)),
    ← Finset.sum_fiberwise univ s (fun x => w x * ((d x i - rowAverage w s d (s x) i) *
      (a x j - rowAverage w s a (s x) j))), Finset.sum_congr rfl fun c _ => h1 c,
    Finset.sum_add_distrib, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  show _ = (Real.sqrt (rowWeight w s c) * rowAverage w s d c i) *
    (Real.sqrt (rowWeight w s c) * rowAverage w s a c j)
  calc _ = (Real.sqrt (rowWeight w s c) * Real.sqrt (rowWeight w s c)) *
      (rowAverage w s d c i * rowAverage w s a c j) := by rw [Real.mul_self_sqrt (hs c).le]
    _ = _ := by ring

omit hs [Fintype S] [DecidableEq S] in
/-- The Cauchy--Schwarz inequality for a weighted sum of outer products. -/
theorem weighted_outer_le (d : ι → I → ℝ) (a : ι → J → ℝ) :
    frobNorm (Matrix.of fun i j => ∑ x, w x * (d x i * a x j)) ≤
      Real.sqrt ((∑ x, w x * ∑ j, a x j ^ 2) * ∑ x, w x * ∑ i, d x i ^ 2) := by
  unfold frobNorm
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ i j, (∑ x, w x * (d x i * a x j)) ^ 2 ≤
      (∑ x, w x * d x i ^ 2) * ∑ x, w x * a x j ^ 2 := by
    intro i j
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (w x) * d x i)
      (fun x => Real.sqrt (w x) * a x j)
    have e1 : ∀ x, Real.sqrt (w x) * d x i * (Real.sqrt (w x) * a x j) = w x * (d x i * a x j) := by
      intro x
      calc _ = (Real.sqrt (w x) * Real.sqrt (w x)) * (d x i * a x j) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (hw x)]
    have e2 : ∀ x y, (Real.sqrt (w x) * y) ^ 2 = w x * y ^ 2 := fun x y => by
      rw [mul_pow, Real.sq_sqrt (hw x)]
    simp only [e1, e2] at h
    exact h
  calc ∑ i, ∑ j, (∑ x, w x * (d x i * a x j)) ^ 2
      ≤ ∑ i, ∑ j, (∑ x, w x * d x i ^ 2) * ∑ x, w x * a x j ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (∑ i, ∑ x, w x * d x i ^ 2) * ∑ j, ∑ x, w x * a x j ^ 2 := by
        rw [Finset.sum_mul_sum]
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset J)), mul_comm]
        simp only [Finset.mul_sum]

omit [Fintype ι] [DecidableEq S] hw hs in
/-- A lower bound of `‖H y‖` on the rows of `D` bounds `‖D Hᵀ‖_F` from below. -/
theorem lower_bound_rows {H : Matrix J S ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (D : Matrix I S ℝ)
    (h : ∀ i, σ ^ 2 * ∑ c, D i c ^ 2 ≤ ∑ j, (H.mulVec (D i)) j ^ 2) :
    σ * frobNorm D ≤ frobNorm (D * H.transpose) := by
  unfold frobNorm
  rw [← Real.sqrt_sq hσ, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => (h i).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end ClassTables

end
end LTIntRelease.LTInt.Ch6
