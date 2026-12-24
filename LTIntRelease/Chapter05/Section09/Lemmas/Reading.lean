/- Definition 553 and helper lemmas of Theorem 554 and Corollary 556: the flow from zero converges to the solution
of minimal norm, the contribution of the bypass branch and its spectral bound. -/
import LTIntRelease.Chapter05.Section06.Lemmas.Curvature
import LTIntRelease.Chapter05.Section08.Lemmas.Cyclic

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

/-! ### The flow from zero and the solution of minimal norm -/

section MinNorm
variable {P G : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- `A* z` with `A A* z = T` is the preimage of `T` of minimal norm. -/
theorem min_norm_le (A : P →ₗ[ℝ] G) (At : G →ₗ[ℝ] P) (hadj : ∀ u y, ⟪A u, y⟫_ℝ = ⟪u, At y⟫_ℝ)
    {z T : G} (hz : A (At z) = T) {v : P} (hv : A v = T) : ‖At z‖ ≤ ‖v‖ := by
  have h1 : ‖At z‖ ^ 2 = ⟪v, At z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← hadj, ← hadj, hz, hv]
  have h2 := real_inner_le_norm v (At z)
  by_contra hc
  push_neg at hc
  have h3 : 0 < ‖At z‖ := (norm_nonneg v).trans_lt hc
  nlinarith

/-- The flow `u' = -A* g(A u)` from zero converges to `A* z`, `A A* z = T`, if the field `g` is strongly
monotone at `T` on every ball. -/
theorem flow_min_norm (A : P →ₗ[ℝ] G) (At : G →ₗ[ℝ] P) (hadj : ∀ u y, ⟪A u, y⟫_ℝ = ⟪u, At y⟫_ℝ)
    {z T : G} (hz : A (At z) = T) (g : G → G)
    (hg : ∀ r : ℝ, ∃ c > 0, ∀ y, ‖y - T‖ ≤ r → c * ‖y - T‖ ^ 2 ≤ ⟪g y, y - T⟫_ℝ)
    (u : ℝ → P) (h0 : u 0 = 0) (hc : ContinuousOn u (Set.Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (-At (g (A (u t)))) (Set.Ici t) t) :
    Tendsto u atTop (𝓝 (At z)) := by
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ P, W = LinearMap.range At := ⟨_, rfl⟩
  -- the flow stays in the image of `A*`
  have hmem : ∀ t, 0 ≤ t → u t ∈ W := by
    intro t ht
    rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
    intro n hn
    have h1 := constant_of_has_deriv_right_zero (f := fun s => ⟪n, u s⟫_ℝ) (a := 0) (b := t)
      (continuousOn_const.inner (hc.mono Set.Icc_subset_Ici_self)) (by
        intro s hs
        have h2 := (hasDerivWithinAt_const s (Set.Ici s) n).inner ℝ (hd s hs.1)
        refine h2.congr_deriv ?_
        rw [inner_zero_left, add_zero, inner_neg_right, neg_eq_zero, real_inner_comm]
        exact (Submodule.mem_orthogonal W n).1 hn _ (by rw [hW]; exact LinearMap.mem_range_self At _))
      t (Set.right_mem_Icc.2 ht)
    simpa [h0] using h1
  -- `A` is bounded below on this image
  obtain ⟨σ, hσ, hlow⟩ : ∃ σ > 0, ∀ v ∈ W, σ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by
    have hker : LinearMap.ker (A ∘ₗ W.subtype) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
      have hv1 : A v.1 = 0 := hv
      obtain ⟨y, hy⟩ : v.1 ∈ LinearMap.range At := by rw [← hW]; exact v.2
      have h1 : ⟪v.1, v.1⟫_ℝ = 0 := by
        conv_lhs => rw [← hy]
        rw [real_inner_comm, ← hadj, hy, hv1, inner_zero_left]
      exact Subtype.ext (inner_self_eq_zero.1 h1)
    obtain ⟨K, hK, hL⟩ := LinearMap.exists_antilipschitzWith _ hker
    have hK' : (0 : ℝ) < K := NNReal.coe_pos.2 hK
    refine ⟨((K : ℝ) ^ 2)⁻¹, by positivity, fun v hv => ?_⟩
    have h1 := hL.le_mul_dist ⟨v, hv⟩ 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h1
    have h2 : ‖v‖ ≤ K * ‖A v‖ := h1
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at h3
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h3
  have hzW : At z ∈ W := by rw [hW]; exact LinearMap.mem_range_self At z
  have hAd : ∀ t, A (u t - At z) = A (u t) - T := fun t => by rw [map_sub, hz]
  have hVd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ‖u s - At z‖ ^ 2)
      (-(2 * ⟪g (A (u t)), A (u t) - T⟫_ℝ)) (Set.Ici t) t := by
    intro t ht
    have h1 := ((hd t ht).sub_const (At z)).norm_sq
    refine h1.congr_deriv ?_
    rw [inner_neg_right, ← hadj, hAd, real_inner_comm]
    ring
  have hVc : ContinuousOn (fun s => ‖u s - At z‖ ^ 2) (Set.Ici 0) :=
    (hc.sub continuousOn_const).norm.pow 2
  have hmono : ∀ y, 0 ≤ ⟪g y, y - T⟫_ℝ := by
    intro y
    obtain ⟨c, hc0, h⟩ := hg ‖y - T‖
    exact (mul_nonneg hc0.le (sq_nonneg _)).trans (h y le_rfl)
  have hV0 : ∀ t, 0 ≤ t → ‖u t - At z‖ ^ 2 ≤ ‖At z‖ ^ 2 := by
    intro t ht
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun s => ‖u s - At z‖ ^ 2)
      (f' := fun s => -(2 * ⟪g (A (u s)), A (u s) - T⟫_ℝ)) (B := fun _ => ‖At z‖ ^ 2) (B' := fun _ => 0)
      (hVc.mono Set.Icc_subset_Ici_self) (fun s hs => hVd s hs.1) ?_ continuousOn_const
      (fun s _ => hasDerivWithinAt_const _ _ _) ?_ (Set.right_mem_Icc.2 ht)
    · simp [h0]
    · intro s _
      have := hmono (A (u s))
      show -(2 * ⟪g (A (u s)), A (u s) - T⟫_ℝ) ≤ 0
      linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ‖LinearMap.toContinuousLinearMap A‖ * ‖At z‖ := ⟨_, rfl⟩
  obtain ⟨c, hc0, hcb⟩ := hg r
  have hball : ∀ t, 0 ≤ t → ‖A (u t) - T‖ ≤ r := by
    intro t ht
    have h1 : ‖u t - At z‖ ≤ ‖At z‖ := le_of_sq_le_sq_nonneg (norm_nonneg _) (hV0 t ht)
    rw [← hAd, hr]
    exact ((LinearMap.toContinuousLinearMap A).le_opNorm (u t - At z)).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * c * σ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hdec : ∀ t, 0 ≤ t → ‖u t - At z‖ ^ 2 ≤ ‖At z‖ ^ 2 * Real.exp (-a * t) := by
    intro t ht
    have hexp : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * s) * a) s := by
      intro s
      simpa using ((hasDerivAt_id' s).const_mul a).exp
    have h1 : ‖u t - At z‖ ^ 2 * Real.exp (a * t) ≤ ‖At z‖ ^ 2 := by
      refine image_le_of_deriv_right_le_deriv_boundary
        (f := fun s => ‖u s - At z‖ ^ 2 * Real.exp (a * s))
        (f' := fun s => -(2 * ⟪g (A (u s)), A (u s) - T⟫_ℝ) * Real.exp (a * s) +
          ‖u s - At z‖ ^ 2 * (Real.exp (a * s) * a)) (B := fun _ => ‖At z‖ ^ 2) (B' := fun _ => 0)
        ?_ (fun s hs => (hVd s hs.1).mul (hexp s).hasDerivWithinAt) ?_ continuousOn_const
        (fun s _ => hasDerivWithinAt_const _ _ _) ?_ (Set.right_mem_Icc.2 ht)
      · exact (hVc.mono Set.Icc_subset_Ici_self).mul
          (fun s _ => (hexp s).continuousAt.continuousWithinAt)
      · simp [h0]
      · intro s hs
        have h2 := hcb _ (hball s hs.1)
        have h3 := hlow _ (W.sub_mem (hmem s hs.1) hzW)
        rw [hAd] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
        show -(2 * ⟪g (A (u s)), A (u s) - T⟫_ℝ) * Real.exp (a * s) +
          ‖u s - At z‖ ^ 2 * (Real.exp (a * s) * a) ≤ 0
        have h5 : a * ‖u s - At z‖ ^ 2 - 2 * ⟪g (A (u s)), A (u s) - T⟫_ℝ ≤ 0 := by
          rw [ha]
          nlinarith
        have h6 := mul_nonpos_of_nonpos_of_nonneg h5 (Real.exp_pos (a * s)).le
        linarith
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  have hlim : Tendsto (fun t => ‖At z‖ ^ 2 * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 ha0)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (‖At z‖ ^ 2)
  have hsq : Tendsto (fun t => ‖u t - At z‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => hdec t ht) hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h1

end MinNorm

/-! ### The logarithmic loss on centered logits -/

section Centered
variable {Y : Type*} [Fintype Y]

/-- The centered logits. -/
def cenSpace (Y : Type*) [Fintype Y] : Submodule ℝ (EuclideanSpace ℝ Y) where
  carrier := {v | ∑ a, v a = 0}
  add_mem' := by
    intro v w hv hw
    show ∑ a, (v a + w a) = 0
    rw [Finset.sum_add_distrib, show ∑ a, v a = 0 from hv, show ∑ a, w a = 0 from hw, add_zero]
  zero_mem' := by
    show ∑ _a : Y, (0 : ℝ) = 0
    exact Finset.sum_const_zero
  smul_mem' := by
    intro c v hv
    show ∑ a, c * v a = 0
    rw [← Finset.mul_sum, show ∑ a, v a = 0 from hv, mul_zero]

/-- The value of a coordinate of a centered vector. -/
def cval (v : cenSpace Y) (a : Y) : ℝ := (v : EuclideanSpace ℝ Y) a

theorem cval_sum (v : cenSpace Y) : ∑ a, cval v a = 0 := v.2

theorem cval_add (v w : cenSpace Y) (a : Y) : cval (v + w) a = cval v a + cval w a := rfl

theorem cval_sub (v w : cenSpace Y) (a : Y) : cval (v - w) a = cval v a - cval w a := rfl

theorem cval_smul (c : ℝ) (v : cenSpace Y) (a : Y) : cval (c • v) a = c * cval v a := rfl

/-- The coordinate as a linear map. -/
def cvalL (a : Y) : cenSpace Y →ₗ[ℝ] ℝ where
  toFun v := cval v a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cval_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → cenSpace Y) (a : Y) :
    cval (∑ i ∈ s, c i • f i) a = ∑ i ∈ s, c i * cval (f i) a := by
  show cvalL a (∑ i ∈ s, c i • f i) = _
  rw [map_sum]
  rfl

theorem cen_inner (v w : cenSpace Y) : ⟪v, w⟫_ℝ = ∑ a, cval v a * cval w a := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [real_inner_comm]
  rfl

theorem cen_norm_sq (v : cenSpace Y) : ‖v‖ ^ 2 = ∑ a, cval v a ^ 2 := euc_norm_sq (v : EuclideanSpace ℝ Y)

variable [Nonempty Y]

/-- The centered logarithms of a positive law. -/
def cenLog (p : Y → ℝ) : cenSpace Y :=
  ⟨(WithLp.equiv 2 (Y → ℝ)).symm (centeredLog p), natcanc_centeredLog_sum p⟩

/-- The difference of the predictions with two tables of logits. -/
def cenDiff (v w : cenSpace Y) : cenSpace Y :=
  ⟨(WithLp.equiv 2 (Y → ℝ)).symm fun a => softmax (cval v) a - softmax (cval w) a, by
    show ∑ a, (softmax (cval v) a - softmax (cval w) a) = 0
    rw [Finset.sum_sub_distrib, natcanc_sum_softmax, natcanc_sum_softmax, sub_self]⟩

theorem cval_cenDiff (v w : cenSpace Y) (a : Y) :
    cval (cenDiff v w) a = softmax (cval v) a - softmax (cval w) a := rfl

/-- The gradient of the logarithmic loss is strongly monotone on bounded centered logits. -/
theorem softmax_monotone (l₀ : Y → ℝ) (r : ℝ) (hr : 0 ≤ r) : ∃ c > 0, ∀ v : Y → ℝ, ∑ a, v a = 0 →
    (∀ a, |v a| ≤ r) →
      c * ∑ a, v a ^ 2 ≤ ∑ a, (softmax (fun b => l₀ b + v b) a - softmax l₀ a) * v a := by
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a, |l₀ a| + r := ⟨_, rfl⟩
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Real.exp (-B) / (Fintype.card Y * Real.exp B), by positivity, fun v hv hvr => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-B) / (Fintype.card Y * Real.exp B) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  rw [← hc]
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, |l₀ a + s * v a| ≤ B := by
    intro s hs a
    have h1 : |l₀ a| ≤ ∑ a, |l₀ a| :=
      Finset.single_le_sum (f := fun a => |l₀ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : |s * v a| ≤ r := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hvr a)
    rw [hB]
    exact (abs_add _ _).trans (add_le_add h1 h2)
  have hq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, c ≤ softmax (fun b => l₀ b + s * v b) a := by
    intro s hs a
    rw [hc]
    unfold softmax
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (abs_le.1 (hbd s hs a)).1)
      (natcanc_Z_pos _) ?_
    calc ∑ b, Real.exp (l₀ b + s * v b) ≤ ∑ _b : Y, Real.exp B :=
          Finset.sum_le_sum fun b _ => Real.exp_le_exp.2 (abs_le.1 (hbd s hs b)).2
      _ = Fintype.card Y * Real.exp B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm := natcanc_monotoneOn
    (fun s => ∑ a, softmax (fun b => l₀ b + s * v b) a * v a - c * (∑ a, v a ^ 2) * s)
    (fun s => logsumexpHessian (fun b => l₀ b + s * v b) v - c * ∑ a, v a ^ 2)
    (fun s => by
      have h1 : HasDerivAt (fun s : ℝ => c * (∑ a, v a ^ 2) * s) (c * ∑ a, v a ^ 2) s := by
        simpa using (hasDerivAt_id' s).const_mul (c * ∑ a, v a ^ 2)
      exact (natcanc_hasDerivAt_grad l₀ v s).sub h1)
    (fun s hs => sub_nonneg.2 (lse_hess_lower Finset.univ _ v c hc0 (fun a _ => hq s hs a)
      (fun a h => absurd (Finset.mem_univ a) h) hv))
  have h1 := hm (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [zero_mul, add_zero, mul_zero, sub_zero, one_mul, mul_one] at h1
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib]
  linarith

theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

end Centered

/-! ### The upper output with a bypass branch -/

section Upper
variable {X C Y : Type*} [Fintype X] [Fintype C] [Fintype Y]

/-- The coefficients of the upper output: `A_c` (a constant term and a matrix, `Option Y`) and the rows of the
bypass branch, all in centered coordinates. -/
abbrev UpParam (X C Y : Type*) [Fintype X] [Fintype C] [Fintype Y] :=
  PiLp 2 fun _ : (Option Y ⊕ X) × C => cenSpace Y

/-- The tables of centered upper logits. -/
abbrev UpTable (X C Y : Type*) [Fintype X] [Fintype C] [Fintype Y] :=
  PiLp 2 fun _ : X × C => cenSpace Y

/-- The row `(1, h_x)` of the matrix `H`. -/
def feat (h : X → cenSpace Y) (x : X) : Option Y → ℝ
  | none => 1
  | some y => cval (h x) y

/-- The matrix `H H*`. -/
def gram (h : X → cenSpace Y) : Matrix X X ℝ := fun x x' => ∑ i, feat h x i * feat h x' i

/-- The upper output `Y_{x,c} = A_c (1, h_x) + κ d_{x,c}`. -/
def upOut (h : X → cenSpace Y) (κ : ℝ) : UpParam X C Y →ₗ[ℝ] UpTable X C Y where
  toFun u := (WithLp.equiv 2 (X × C → cenSpace Y)).symm fun p =>
    ∑ i, feat h p.1 i • u (Sum.inl i, p.2) + κ • u (Sum.inr p.1, p.2)
  map_add' u v := by
    refine funext fun p => ?_
    show ∑ i, feat h p.1 i • (u (Sum.inl i, p.2) + v (Sum.inl i, p.2)) +
        κ • (u (Sum.inr p.1, p.2) + v (Sum.inr p.1, p.2)) =
      (∑ i, feat h p.1 i • u (Sum.inl i, p.2) + κ • u (Sum.inr p.1, p.2)) +
        (∑ i, feat h p.1 i • v (Sum.inl i, p.2) + κ • v (Sum.inr p.1, p.2))
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  map_smul' a u := by
    refine funext fun p => ?_
    show ∑ i, feat h p.1 i • (a • u (Sum.inl i, p.2)) + κ • (a • u (Sum.inr p.1, p.2)) =
      a • (∑ i, feat h p.1 i • u (Sum.inl i, p.2) + κ • u (Sum.inr p.1, p.2))
    rw [smul_add, Finset.smul_sum, smul_comm κ a]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem upOut_apply (h : X → cenSpace Y) (κ : ℝ) (u : UpParam X C Y) (p : X × C) :
    upOut h κ u p = ∑ i, feat h p.1 i • u (Sum.inl i, p.2) + κ • u (Sum.inr p.1, p.2) := rfl

/-- The adjoint of the output map. -/
def upAdj (h : X → cenSpace Y) (κ : ℝ) : UpTable X C Y →ₗ[ℝ] UpParam X C Y where
  toFun z := (WithLp.equiv 2 ((Option Y ⊕ X) × C → cenSpace Y)).symm fun q =>
    Sum.elim (fun i => ∑ x, feat h x i • z (x, q.2)) (fun x => κ • z (x, q.2)) q.1
  map_add' z z' := by
    refine funext fun q => ?_
    obtain ⟨q | q, c⟩ := q
    · show ∑ x, feat h x q • (z (x, c) + z' (x, c)) =
        ∑ x, feat h x q • z (x, c) + ∑ x, feat h x q • z' (x, c)
      simp only [smul_add, Finset.sum_add_distrib]
    · exact smul_add κ (z (q, c)) (z' (q, c))
  map_smul' a z := by
    refine funext fun q => ?_
    obtain ⟨q | q, c⟩ := q
    · show ∑ x, feat h x q • (a • z (x, c)) = a • ∑ x, feat h x q • z (x, c)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
    · exact smul_comm κ a (z (q, c))

theorem upAdj_inl (h : X → cenSpace Y) (κ : ℝ) (z : UpTable X C Y) (i : Option Y) (c : C) :
    upAdj h κ z (Sum.inl i, c) = ∑ x, feat h x i • z (x, c) := rfl

theorem upAdj_inr (h : X → cenSpace Y) (κ : ℝ) (z : UpTable X C Y) (x : X) (c : C) :
    upAdj h κ z (Sum.inr x, c) = κ • z (x, c) := rfl

theorem up_adjoint (h : X → cenSpace Y) (κ : ℝ) (u : UpParam X C Y) (z : UpTable X C Y) :
    ⟪upOut h κ u, z⟫_ℝ = ⟪u, upAdj h κ z⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [upOut_apply, upAdj_inl, upAdj_inr, inner_add_left, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- `(H H* ⊕ κ²) z`. -/
theorem upOut_upAdj (h : X → cenSpace Y) (κ : ℝ) (z : UpTable X C Y) (x : X) (c : C) :
    upOut h κ (upAdj h κ z) (x, c) = ∑ x', gram h x x' • z (x', c) + κ ^ 2 • z (x, c) := by
  rw [upOut_apply]
  simp only [upAdj_inl, upAdj_inr, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← pow_two]
  congr 1
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.sum_smul]
  rfl

theorem gram_quad (h : X → cenSpace Y) (v w : X → ℝ) :
    ∑ x, v x * ∑ x', gram h x x' * w x' =
      ∑ i, (∑ x, v x * feat h x i) * ∑ x', w x' * feat h x' i := by
  have h1 : ∀ i, (∑ x, v x * feat h x i) * ∑ x', w x' * feat h x' i =
      ∑ x, ∑ x', v x * feat h x i * (w x' * feat h x' i) := fun i => Finset.sum_mul_sum _ _ _ _
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  unfold gram
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [DecidableEq X]

/-- The matrix `H H* + κ² I`. -/
def ridge (h : X → cenSpace Y) (κ : ℝ) : Matrix X X ℝ := gram h + κ ^ 2 • (1 : Matrix X X ℝ)

theorem ridge_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (h : X → cenSpace Y) (κ : ℝ) (f : X → E)
    (x : X) : ∑ x', ridge h κ x x' • f x' = ∑ x', gram h x x' • f x' + κ ^ 2 • f x := by
  have h1 : ∀ x', ridge h κ x x' • f x' =
      gram h x x' • f x' + if x = x' then κ ^ 2 • f x' else 0 := by
    intro x'
    unfold ridge
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_smul]
    congr 1
    split_ifs
    · rw [smul_eq_mul, mul_one]
    · rw [smul_zero, zero_smul]
  rw [Finset.sum_congr rfl fun x' _ => h1 x', Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _)]

theorem ridge_det (h : X → cenSpace Y) {κ : ℝ} (hκ : 0 < κ) : IsUnit (ridge h κ).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hv
  have h2 : ∀ x, ∑ x', gram h x x' * v x' + κ ^ 2 * v x = 0 := by
    intro x
    have h3 := ridge_sum h κ v x
    simp only [smul_eq_mul] at h3
    rw [← h3]
    exact congrFun h1 x
  have h4 : ∑ x, v x * ∑ x', gram h x x' * v x' + κ ^ 2 * ∑ x, v x ^ 2 = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    have := h2 x
    linear_combination v x * this
  rw [gram_quad] at h4
  have h5 : 0 ≤ ∑ i, (∑ x, v x * feat h x i) * ∑ x', v x' * feat h x' i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h6 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have h7 : ∑ x, v x ^ 2 = 0 := by
    have h8 : 0 < κ ^ 2 := by positivity
    nlinarith
  funext x
  have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (v x)).1 h7 x (Finset.mem_univ x)
  exact pow_eq_zero_iff two_ne_zero |>.1 h8

theorem matrix_inv_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {M N : Matrix X X ℝ} (hMN : M * N = 1)
    (f : X → E) (x : X) : ∑ x', M x x' • ∑ x'', N x' x'' • f x'' = f x := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h1 : ∀ x'', ∑ x', (M x x' * N x' x'') • f x'' = if x = x'' then f x'' else 0 := by
    intro x''
    rw [← Finset.sum_smul, ← Matrix.mul_apply, hMN, Matrix.one_apply]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  rw [Finset.sum_congr rfl fun x'' _ => h1 x'', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- `(H H* + κ² I)⁻¹ T`. -/
def ridgeSol (h : X → cenSpace Y) (κ : ℝ) (T : X → C → cenSpace Y) : UpTable X C Y :=
  (WithLp.equiv 2 (X × C → cenSpace Y)).symm fun p => ∑ x', (ridge h κ)⁻¹ p.1 x' • T x' p.2

theorem ridgeSol_eq (h : X → cenSpace Y) {κ : ℝ} (hκ : 0 < κ) (T : X → C → cenSpace Y) (x : X) (c : C) :
    ∑ x', gram h x x' • ridgeSol h κ T (x', c) + κ ^ 2 • ridgeSol h κ T (x, c) = T x c := by
  rw [← ridge_sum h κ (fun x' => ridgeSol h κ T (x', c)) x]
  exact matrix_inv_sum (Matrix.mul_nonsing_inv _ (ridge_det h hκ)) (fun x' => T x' c) x

/-- The solution of minimal norm `u_* = [H, κ I]* (H H* + κ² I)⁻¹ T`. -/
def minSol (h : X → cenSpace Y) (κ : ℝ) (T : X → C → cenSpace Y) : UpParam X C Y :=
  upAdj h κ (ridgeSol h κ T)

theorem upOut_minSol (h : X → cenSpace Y) {κ : ℝ} (hκ : 0 < κ) (T : X → C → cenSpace Y) (p : X × C) :
    upOut h κ (minSol h κ T) p = T p.1 p.2 := by
  obtain ⟨x, c⟩ := p
  exact (upOut_upAdj h κ _ x c).trans (ridgeSol_eq h hκ T x c)

/-- The spectral bound: on the image of `H` the operator `(H H* + κ² I)⁻¹` has norm at most `(λ + κ²)⁻¹`. -/
theorem ridge_bound (h : X → cenSpace Y) {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : IsLeast {μ : ℝ | 0 < μ ∧ ∃ v : X → ℝ, v ≠ 0 ∧ (gram h).mulVec v = μ • v} lam)
    (z f : X → ℝ) (hz : ∀ x, ∑ x', gram h x x' * z x' + κ ^ 2 * z x = f x)
    (hf : ∃ q : Option Y → ℝ, ∀ x, f x = ∑ i, feat h x i * q i) :
    (lam + κ ^ 2) ^ 2 * ∑ x, z x ^ 2 ≤ ∑ x, f x ^ 2 := by
  obtain ⟨q, hq⟩ := hf
  have hsym : (gram h).IsHermitian := by
    refine Matrix.IsHermitian.ext fun x x' => ?_
    rw [star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsw : ∀ v w : X → ℝ, ∑ x, v x * ∑ x', gram h x x' * w x' =
      ∑ x, w x * ∑ x', gram h x x' * v x' := by
    intro v w
    rw [gram_quad, gram_quad]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis X ℝ (EuclideanSpace ℝ X), b = hsym.eigenvectorBasis := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : X → ℝ, e = hsym.eigenvalues := ⟨_, rfl⟩
  have hbe : ∀ i x, ∑ x', gram h x x' * b i x' = e i * b i x := by
    intro i x
    rw [hb, he]
    exact congrFun (hsym.mulVec_eigenvectorBasis i) x
  have hin : ∀ v w : EuclideanSpace ℝ X, ⟪v, w⟫_ℝ = ∑ x, v x * w x := by
    intro v w
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_comm]
    rfl
  obtain ⟨Z, hZ⟩ : ∃ Z : EuclideanSpace ℝ X, Z = (WithLp.equiv 2 (X → ℝ)).symm z := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : EuclideanSpace ℝ X, W = (WithLp.equiv 2 (X → ℝ)).symm fun x =>
    ∑ x', gram h x x' * z x' := ⟨_, rfl⟩
  have hbW : ∀ i, ⟪b i, W⟫_ℝ = e i * ⟪b i, Z⟫_ℝ := by
    intro i
    rw [hin, hin, hW, hZ]
    show ∑ x, b i x * ∑ x', gram h x x' * z x' = e i * ∑ x, b i x * z x
    rw [hsw (fun x => b i x) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hbe i x]
    ring
  have hbne : ∀ i, (fun x => b i x) ≠ 0 := by
    intro i h0
    have h1 := b.orthonormal.1 i
    have h2 : b i = 0 := h0
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  have hquad : ∀ i, 0 ≤ e i := by
    intro i
    have h1 : ∑ x, b i x * ∑ x', gram h x x' * b i x' = e i * ∑ x, b i x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hbe i x]; ring
    rw [gram_quad] at h1
    have h2 : ∑ x, b i x ^ 2 = 1 := by
      rw [← euc_norm_sq, b.orthonormal.1 i, one_pow]
    rw [h2, mul_one] at h1
    rw [← h1]
    exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hker : ∀ i, e i = 0 → ⟪b i, Z⟫_ℝ = 0 := by
    intro i hi
    have h1 : ∑ x, b i x * ∑ x', gram h x x' * b i x' = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hbe i x, hi, zero_mul, mul_zero]
    rw [gram_quad] at h1
    have h2 : ∀ j, ∑ x, b i x * feat h x j = 0 := fun j =>
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 h1 j
        (Finset.mem_univ j))
    have h3 : ∑ x, b i x * f x = 0 := by
      simp only [hq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h4 : ∀ x, b i x * (feat h x j * q j) = b i x * feat h x j * q j := fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => h4 x, ← Finset.sum_mul, h2 j, zero_mul]
    have h5 : ∑ x, b i x * f x = ⟪b i, W⟫_ℝ + κ ^ 2 * ⟪b i, Z⟫_ℝ := by
      rw [hin, hin, hW, hZ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hz x]
      show b i x * (∑ x', gram h x x' * z x' + κ ^ 2 * z x) =
        b i x * ∑ x', gram h x x' * z x' + κ ^ 2 * (b i x * z x)
      ring
    rw [h3, hbW, hi, zero_mul, zero_add] at h5
    exact (mul_eq_zero.1 h5.symm).resolve_left (by positivity)
  have hlow : lam * ∑ x, z x ^ 2 ≤ ∑ x, z x * ∑ x', gram h x x' * z x' := by
    have h1 : ∑ x, z x ^ 2 = ∑ i, ⟪b i, Z⟫_ℝ * ⟪b i, Z⟫_ℝ := by
      have h2 := b.sum_inner_mul_inner Z Z
      have h3 : ⟪Z, Z⟫_ℝ = ∑ x, z x ^ 2 := by
        rw [hin, hZ]
        exact Finset.sum_congr rfl fun x _ => (pow_two _).symm
      rw [← h3, ← h2]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm Z (b i)]
    have h2 : ∑ x, z x * ∑ x', gram h x x' * z x' = ∑ i, e i * (⟪b i, Z⟫_ℝ * ⟪b i, Z⟫_ℝ) := by
      have h2 := b.sum_inner_mul_inner Z W
      have h3 : ⟪Z, W⟫_ℝ = ∑ x, z x * ∑ x', gram h x x' * z x' := by
        rw [hin, hZ, hW]
        rfl
      rw [← h3, ← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbW, real_inner_comm Z (b i)]
      ring
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : e i = 0
    · rw [hker i hi, hi]
      simp
    · refine mul_le_mul_of_nonneg_right (hlam.2 ⟨lt_of_le_of_ne (hquad i) (Ne.symm hi), _, hbne i, ?_⟩)
        (mul_self_nonneg _)
      exact funext fun x => hbe i x
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ x, z x ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
  have h1 : (lam + κ ^ 2) * a ≤ ∑ x, z x * f x := by
    have h2 : ∑ x, z x * f x = ∑ x, z x * ∑ x', gram h x x' * z x' + κ ^ 2 * a := by
      rw [ha, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [← hz x]; ring
    rw [h2, ha]
    linarith
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z f
  rw [← ha] at h2 ⊢
  have hl0 : 0 ≤ lam + κ ^ 2 := by
    have := hlam.1.1
    positivity
  have h3 := (pow_le_pow_left₀ (mul_nonneg hl0 ha0) h1 2).trans h2
  rcases ha0.eq_or_lt with h4 | h4
  · rw [← h4, mul_zero]
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  · refine le_of_mul_le_mul_left ?_ h4
    nlinarith

end Upper

/-! ### The gradient of the upper loss -/

section Loss
variable {X C Y : Type*} [Fintype X] [Fintype C] [Fintype Y] [Nonempty Y]

/-- The upper loss with the weights `w` of the visits and the target laws `q`. -/
def upLoss (h : X → cenSpace Y) (κ : ℝ) (w : X × C → ℝ) (q : X × C → Y → ℝ) (u : UpParam X C Y) : ℝ :=
  ∑ p, w p * crossEnt (q p) (cval (upOut h κ u p))

/-- The gradient of the loss in the logits. -/
def lossField (w : X × C → ℝ) (T : X → C → cenSpace Y) (y : UpTable X C Y) : UpTable X C Y :=
  (WithLp.equiv 2 (X × C → cenSpace Y)).symm fun p => w p • cenDiff (y p) (T p.1 p.2)

theorem upLoss_differentiable (h : X → cenSpace Y) (κ : ℝ) (w : X × C → ℝ) (q : X × C → Y → ℝ) :
    Differentiable ℝ (upLoss h κ w q) := by
  have hco : ∀ (p : X × C) (a : Y), Differentiable ℝ fun u : UpParam X C Y => cval (upOut h κ u p) a := by
    intro p a
    let ℓ : UpParam X C Y →ₗ[ℝ] ℝ :=
      { toFun := fun u => cval (upOut h κ u p) a
        map_add' := fun u v => by rw [map_add]; rfl
        map_smul' := fun c u => by rw [map_smul]; rfl }
    exact (LinearMap.toContinuousLinearMap ℓ).differentiable
  unfold upLoss crossEnt softmax
  simp only [div_eq_mul_inv]
  refine Differentiable.sum fun p _ => Differentiable.const_mul (Differentiable.neg
    (Differentiable.sum fun a _ => Differentiable.const_mul (Differentiable.log
      (f := fun u => Real.exp (cval (upOut h κ u p) a) * (∑ b, Real.exp (cval (upOut h κ u p) b))⁻¹) ?_ ?_) _)) _
  · exact (hco p a).exp.mul (Differentiable.inv (Differentiable.sum fun b _ => (hco p b).exp) fun u =>
      (natcanc_Z_pos (cval (upOut h κ u p))).ne')
  · exact fun u => (mul_pos (Real.exp_pos _) (inv_pos.2 (natcanc_Z_pos (cval (upOut h κ u p))))).ne'

theorem upLoss_gradient (h : X → cenSpace Y) (κ : ℝ) (w : X × C → ℝ) (q : X × C → Y → ℝ)
    (hq : ∀ p, ∑ a, q p a = 1) (T : X → C → cenSpace Y) (hT : ∀ p, softmax (cval (T p.1 p.2)) = q p)
    (u : UpParam X C Y) :
    gradient (upLoss h κ w q) u = upAdj h κ (lossField w T (upOut h κ u)) := by
  refine ext_inner_right ℝ fun v => ?_
  have h1 := line_first (upLoss_differentiable h κ w q) u v 0
  rw [zero_smul, add_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => upLoss h κ w q (u + s • v)) (∑ p, w p *
      (∑ a, softmax (fun b => cval (upOut h κ u p) b + 0 * cval (upOut h κ v p) b) a *
        cval (upOut h κ v p) a - ∑ a, q p a * cval (upOut h κ v p) a)) 0 := by
    have e : (fun s : ℝ => upLoss h κ w q (u + s • v)) = fun s => ∑ p, w p * crossEnt (q p) fun a =>
        cval (upOut h κ u p) a + s * cval (upOut h κ v p) a := by
      funext s
      unfold upLoss
      rw [map_add, map_smul]
      rfl
    rw [e]
    exact HasDerivAt.sum fun p _ => (crossEnt_hasDerivAt (q p) _ _ (hq p) 0).const_mul (w p)
  rw [h1.unique h2, real_inner_comm, ← up_adjoint, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  show _ = ⟪upOut h κ v p, w p • cenDiff (upOut h κ u p) (T p.1 p.2)⟫_ℝ
  rw [real_inner_smul_right, cen_inner]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cval_cenDiff, hT p]
  simp only [zero_mul, add_zero]
  ring

theorem lossField_monotone (w : X × C → ℝ) (hw : ∀ p, 0 < w p) (T : X → C → cenSpace Y) (Tt : UpTable X C Y)
    (hTt : ∀ p, Tt p = T p.1 p.2) (r : ℝ) : ∃ c > 0, ∀ y : UpTable X C Y, ‖y - Tt‖ ≤ r →
      c * ‖y - Tt‖ ^ 2 ≤ ⟪lossField w T y, y - Tt⟫_ℝ := by
  have h1 := fun p : X × C => softmax_monotone (cval (T p.1 p.2)) |r| (abs_nonneg r)
  choose c hc0 hc using h1
  obtain ⟨c₀, hc₀, hmin⟩ := exists_pos_le (fun p => w p * c p) fun p => mul_pos (hw p) (hc0 p)
  refine ⟨c₀, hc₀, fun y hy => ?_⟩
  have h2 : ‖y - Tt‖ ^ 2 = ∑ p, ‖y p - T p.1 p.2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hTt p]
    rfl
  rw [h2, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨v, hv⟩ : ∃ v, v = y p - T p.1 p.2 := ⟨_, rfl⟩
  have h3 : ‖v‖ ≤ |r| := by
    have h4 : ‖v‖ ^ 2 ≤ ‖y - Tt‖ ^ 2 := by
      rw [h2, hv]
      exact Finset.single_le_sum (f := fun p : X × C => ‖y p - T p.1 p.2‖ ^ 2)
        (fun p _ => sq_nonneg _) (Finset.mem_univ p)
    exact (le_of_sq_le_sq_nonneg (norm_nonneg _) h4).trans (hy.trans (le_abs_self r))
  have h5 := hc p (cval v) (cval_sum v) fun a => by
    have h6 : cval v a ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [cen_norm_sq]
      exact Finset.single_le_sum (f := fun a => cval v a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    exact (abs_le_of_sq_le_sq h6 (norm_nonneg _)).trans h3
  have h7 : (fun b => cval (T p.1 p.2) b + cval v b) = cval (y p) := by
    funext b
    rw [hv, cval_sub]
    ring
  rw [h7, ← cen_norm_sq] at h5
  have h8 : ⟪lossField w T y p, (y - Tt) p⟫_ℝ =
      w p * ∑ a, (softmax (cval (y p)) a - softmax (cval (T p.1 p.2)) a) * cval v a := by
    have h9 : (y - Tt) p = v := by rw [hv, ← hTt p]; rfl
    rw [h9]
    show ⟪w p • cenDiff (y p) (T p.1 p.2), v⟫_ℝ = _
    rw [real_inner_smul_left, cen_inner]
    rfl
  rw [h8, ← hv]
  calc c₀ * ‖v‖ ^ 2 ≤ w p * c p * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hmin p) (sq_nonneg _)
    _ = w p * (c p * ‖v‖ ^ 2) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (hw p).le

end Loss

/-! ### Definition 553. Rectangular table of prefixes -/

/-- Definition 553. Rectangular table of prefixes: the prefixes `x = (u, v)`, the continuations `c`, the class `s =
cls x` of the first step with the law `p s`, the class `F s c` of the second step with the law `q (F s c)`, the
contrasts `ξ`, `ζ` and the linear observation `ℓ` with `α_* > 0`. The diagnostic law is uniform. -/
structure RectTable (U V C S R Y : Type*) [Fintype U] [Fintype V] [Fintype C] [Fintype Y]
    [Nonempty Y] where
  cls : U × V → S
  F : S → C → R
  p : S → Y → ℝ
  q : R → Y → ℝ
  p_pos : ∀ s y, 0 < p s y
  q_pos : ∀ r y, 0 < q r y
  p_sum : ∀ s, ∑ y, p s y = 1
  q_sum : ∀ r, ∑ y, q r y = 1
  /-- The first classes are separated by the lower law and by the family of upper responses. -/
  lower_sep : Function.Injective p
  family_sep : Function.Injective fun s c => q (F s c)
  /-- The second classes are separated by the upper law. -/
  upper_sep : Function.Injective q
  ξ : U × V → ℝ
  ζ : C → ℝ
  ℓ : EuclideanSpace ℝ Y →L[ℝ] ℝ
  ξ_class : ∃ f : S → ℝ, ∀ x, ξ x = f (cls x)
  ξ_left : ∀ u, ∑ v, ξ (u, v) = 0
  ξ_right : ∀ v, ∑ u, ξ (u, v) = 0
  ξ_unit : ∑ x, ξ x ^ 2 = Fintype.card (U × V)
  ζ_mean : ∑ c, ζ c = 0
  ζ_unit : ∑ c, ζ c ^ 2 = Fintype.card C
  alpha_pos : 0 < (∑ x, ∑ c, ξ x * ζ c * ℓ (cenLog (q (F (cls x) c)))) /
    (Fintype.card (U × V) * Fintype.card C)

namespace RectTable
variable {U V C S R Y : Type*} [Fintype U] [Fintype V] [Fintype C] [Fintype Y] [Nonempty Y]
  (T : RectTable U V C S R Y)

/-- The centered logarithms `h_x^*` of the lower law. -/
def h (x : U × V) : cenSpace Y := cenLog (T.p (T.cls x))

/-- The centered logarithms `t_{x,c}` of the upper law. -/
def t (x : U × V) (c : C) : cenSpace Y := cenLog (T.q (T.F (T.cls x) c))

/-- `E[ξ ζ ℓ(Z)]` for a table `Z` of upper logits. -/
def contrast (Z : U × V → C → cenSpace Y) : ℝ :=
  (∑ x, ∑ c, T.ξ x * T.ζ c * T.ℓ (Z x c)) / (Fintype.card (U × V) * Fintype.card C)

/-- `α_* = E[ξ ζ ℓ(t)]`. -/
def alphaStar : ℝ := T.contrast T.t

/-- The code after the removal of `ξ`: `h_x - ξ(x) E[ξ h]`. -/
def cutCode (x : U × V) : cenSpace Y :=
  T.h x - T.ξ x • ((Fintype.card (U × V) : ℝ)⁻¹ • ∑ x', T.ξ x' • T.h x')

/-- The contrast of the upper output after the removal of `ξ` from the code, with the preserved inputs of the
direct path. -/
def betaOf (κ : ℝ) (u : UpParam (U × V) C Y) : ℝ :=
  T.contrast fun x c => upOut T.cutCode κ u (x, c)

/-- The norm of a table in `L²` of the diagnostic law. -/
def tableNorm (Z : U × V → C → cenSpace Y) : ℝ :=
  Real.sqrt ((∑ x, ∑ c, ‖Z x c‖ ^ 2) / (Fintype.card (U × V) * Fintype.card C))

/-- The upper loss with the visit weights `w`. -/
def upperLoss (κ : ℝ) (w : (U × V) × C → ℝ) : UpParam (U × V) C Y → ℝ :=
  upLoss T.h κ w fun p => T.q (T.F (T.cls p.1) p.2)

variable [DecidableEq U] [DecidableEq V]

/-- The solution of minimal norm. -/
def minSolution (κ : ℝ) : UpParam (U × V) C Y := minSol T.h κ T.t

/-- `B_* = κ² (H_* H_*^* + κ² I)⁻¹ T`. -/
def bypass (κ : ℝ) (x : U × V) (c : C) : cenSpace Y :=
  κ ^ 2 • ∑ x', (ridge T.h κ)⁻¹ x x' • T.t x' c

/-- `β_*`: the contrast after the removal in the solution of minimal norm. -/
def betaStar (κ : ℝ) : ℝ := T.betaOf κ (T.minSolution κ)

omit [DecidableEq U] [DecidableEq V] in
theorem card_pos (T : RectTable U V C S R Y) : (0 : ℝ) < Fintype.card (U × V) ∧ (0 : ℝ) < Fintype.card C := by
  have h1 := T.alpha_pos
  constructor
  · refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    rw [← h, zero_mul, div_zero] at h1
    exact lt_irrefl _ h1
  · refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    rw [← h, mul_zero, div_zero] at h1
    exact lt_irrefl _ h1

omit [DecidableEq U] [DecidableEq V] in
/-- The code after the removal has no component `ξ`. -/
theorem cut_feat (i : Option Y) : ∑ x, T.ξ x * feat T.cutCode x i = 0 := by
  cases i with
  | none =>
    show ∑ x, T.ξ x * 1 = 0
    simp only [mul_one]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun u _ => T.ξ_left u
  | some y =>
    have hN := T.card_pos.1
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ x, T.ξ x * cval (T.h x) y := ⟨_, rfl⟩
    have h1 : ∀ x, feat T.cutCode x (some y) =
        cval (T.h x) y - T.ξ x * ((Fintype.card (U × V) : ℝ)⁻¹ * a) := by
      intro x
      show cval (T.cutCode x) y = _
      unfold cutCode
      rw [cval_sub, cval_smul, cval_smul, cval_sum_smul, ha]
    have h2 : ∀ x, T.ξ x * feat T.cutCode x (some y) =
        T.ξ x * cval (T.h x) y - T.ξ x ^ 2 * ((Fintype.card (U × V) : ℝ)⁻¹ * a) := fun x => by
      rw [h1 x]
      ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_sub_distrib, ← Finset.sum_mul, T.ξ_unit, ← ha,
      mul_inv_cancel_left₀ hN.ne', sub_self]

omit [DecidableEq U] [DecidableEq V] in
/-- After the removal only the direct path contributes to the contrast. -/
theorem betaOf_eq (κ : ℝ) (u : UpParam (U × V) C Y) :
    T.betaOf κ u = T.contrast fun x c => κ • u (Sum.inr x, c) := by
  unfold betaOf contrast
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨L, hL⟩ : ∃ L : cenSpace Y →ₗ[ℝ] ℝ, L = T.ℓ.toLinearMap ∘ₗ (cenSpace Y).subtype := ⟨_, rfl⟩
  have hLv : ∀ v : cenSpace Y, T.ℓ v = L v := fun v => by rw [hL]; rfl
  simp only [hLv, upOut_apply]
  have h1 : ∀ x, T.ξ x * T.ζ c * L (∑ i, feat T.cutCode x i • u (Sum.inl i, c) + κ • u (Sum.inr x, c)) =
      T.ζ c * ∑ i, T.ξ x * feat T.cutCode x i * L (u (Sum.inl i, c)) +
        T.ξ x * T.ζ c * L (κ • u (Sum.inr x, c)) := by
    intro x
    rw [map_add, map_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ i, ∑ x, T.ξ x * feat T.cutCode x i * L (u (Sum.inl i, c)) = 0 := fun i => by
    rw [← Finset.sum_mul, T.cut_feat i, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const_zero, mul_zero, zero_add]

theorem minSolution_bypass (κ : ℝ) (x : U × V) (c : C) :
    κ • T.minSolution κ (Sum.inr x, c) = T.bypass κ x c := by
  show κ • (κ • ridgeSol T.h κ T.t (x, c)) = _
  rw [smul_smul, ← pow_two]
  rfl

theorem betaStar_eq (κ : ℝ) : T.betaStar κ = T.contrast (T.bypass κ) := by
  unfold betaStar
  rw [betaOf_eq]
  simp only [minSolution_bypass]

omit [DecidableEq U] [DecidableEq V] in
theorem contrast_le (Z : U × V → C → cenSpace Y) : |T.contrast Z| ≤ ‖T.ℓ‖ * tableNorm Z := by
  obtain ⟨hN, hM⟩ := T.card_pos
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (U × V) * Fintype.card C := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have h1 : |∑ x, ∑ c, T.ξ x * T.ζ c * T.ℓ (Z x c)| ≤
      ∑ p : (U × V) × C, |T.ξ p.1 * T.ζ p.2| * (‖T.ℓ‖ * ‖Z p.1 p.2‖) := by
    rw [← Fintype.sum_prod_type (f := fun p : (U × V) × C => T.ξ p.1 * T.ζ p.2 * T.ℓ (Z p.1 p.2))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (T.ℓ.le_opNorm _) (abs_nonneg _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p : (U × V) × C => |T.ξ p.1 * T.ζ p.2|)
    fun p => ‖T.ℓ‖ * ‖Z p.1 p.2‖
  have h3 : ∑ p : (U × V) × C, |T.ξ p.1 * T.ζ p.2| ^ 2 = n := by
    simp only [sq_abs, mul_pow]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_mul_sum _ _ (fun x => T.ξ x ^ 2) fun c => T.ζ c ^ 2).symm.trans ?_
    rw [T.ξ_unit, T.ζ_unit, hn]
  have h4 : ∑ p : (U × V) × C, (‖T.ℓ‖ * ‖Z p.1 p.2‖) ^ 2 = ‖T.ℓ‖ ^ 2 * ∑ x, ∑ c, ‖Z x c‖ ^ 2 := by
    simp only [mul_pow]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
  rw [h3, h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
  unfold contrast tableNorm
  rw [← hn, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, Real.sqrt_div' _ hn0.le]
  refine (h1.trans h2).trans (le_of_eq ?_)
  have h5 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have h6 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have h7 : ∀ N : ℝ, N / Real.sqrt n * n = N * Real.sqrt n := fun N => by
    rw [div_mul_eq_mul_div, div_eq_iff h6, mul_assoc, h5]
  rw [mul_assoc, h7]
  ring

/-- `‖B_*‖ ≤ r_* ‖T‖` if the columns of `T` lie in the image of `H_*`. -/
theorem bypass_norm {κ lam : ℝ} (hκ : 0 < κ)
    (hlam : IsLeast {μ : ℝ | 0 < μ ∧ ∃ v : U × V → ℝ, v ≠ 0 ∧ (gram T.h).mulVec v = μ • v} lam)
    (hT : ∃ q : Option Y → C → cenSpace Y, ∀ x c, T.t x c = ∑ i, feat T.h x i • q i c) :
    tableNorm (T.bypass κ) ≤ κ ^ 2 / (lam + κ ^ 2) * tableNorm T.t := by
  obtain ⟨q, hq⟩ := hT
  have hl : 0 < lam + κ ^ 2 := by
    have := hlam.1.1
    positivity
  have h1 : ∀ c, (lam + κ ^ 2) ^ 2 * ∑ x, ‖ridgeSol T.h κ T.t (x, c)‖ ^ 2 ≤ ∑ x, ‖T.t x c‖ ^ 2 := by
    intro c
    simp only [cen_norm_sq]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    refine ridge_bound T.h hκ hlam (fun x => cval (ridgeSol T.h κ T.t (x, c)) y)
      (fun x => cval (T.t x c) y) (fun x => ?_) ⟨fun i => cval (q i c) y, fun x => ?_⟩
    · have h2 := congrArg (fun v => cval v y) (ridgeSol_eq T.h hκ T.t x c)
      simp only [cval_add, cval_smul, cval_sum_smul] at h2
      exact h2
    · show cval (T.t x c) y = _
      rw [hq x c, cval_sum_smul]
  have h2 : ∑ x, ∑ c, ‖T.bypass κ x c‖ ^ 2 ≤
      (κ ^ 2 / (lam + κ ^ 2)) ^ 2 * ∑ x, ∑ c, ‖T.t x c‖ ^ 2 := by
    have h3 : ∀ x c, ‖T.bypass κ x c‖ ^ 2 = (κ ^ 2) ^ 2 * ‖ridgeSol T.h κ T.t (x, c)‖ ^ 2 := by
      intro x c
      show ‖κ ^ 2 • ridgeSol T.h κ T.t (x, c)‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [h3]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← Finset.mul_sum, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left (h1 c) (sq_nonneg (κ ^ 2))
    linarith
  unfold tableNorm
  have hr : 0 ≤ κ ^ 2 / (lam + κ ^ 2) := by positivity
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hr (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun c _ =>
    sq_nonneg _) (by positivity)), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (by positivity)

end RectTable

/-! ### The cyclic task as a rectangular table -/

namespace Cyclic
variable (k : ℕ) [NeZero k]

/-- The logits `d (e_r - ē)`. -/
def rowLogit (d : ℝ) (r i : ZMod k) : ℝ := d * ((if i = r then 1 else 0) - (k : ℝ)⁻¹)

/-- The normalized even centered function on the classes. -/
def evenFn (s : ZMod k) : ℝ := (k : ℝ) / Real.sqrt (k - 1) * ((if s = 0 then 1 else 0) - (k : ℝ)⁻¹)

variable {k}

theorem sum_ind (r : ZMod k) (g : ZMod k → ℝ) :
    ∑ i, ((if i = r then 1 else 0) - (k : ℝ)⁻¹) * g i = g r - (k : ℝ)⁻¹ * ∑ i, g i := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _), ← Finset.mul_sum]

theorem rowLogit_sum (d : ℝ) (r : ZMod k) : ∑ i, rowLogit k d r i = 0 := by
  have h := sum_target (k := k) d ((r, 0), 0)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  show d * _ = d * ((if i = r + 0 + 0 then 1 else 0) - (k : ℝ)⁻¹)
  rw [add_zero, add_zero]

theorem rowLaw_injective {d : ℝ} (hd : 0 < d) :
    Function.Injective fun r : ZMod k => softmax (rowLogit k d r) := by
  intro r r' h
  have e : ∀ r : ZMod k, softmax (rowLogit k d r) r = (k : ℝ)⁻¹ + gammaCoef k d * rowLogit k d r r := by
    intro r
    have h1 := softmax_target (k := k) hd ((r, 0), 0) r
    have h2 : (target k d ((r, 0), 0) : ZMod k → ℝ) = rowLogit k d r := by
      funext i
      show d * ((if i = r + 0 + 0 then 1 else 0) - (k : ℝ)⁻¹) = d * _
      rw [add_zero, add_zero]
    rw [h2] at h1
    exact h1
  have e' : softmax (rowLogit k d r') r = (k : ℝ)⁻¹ + gammaCoef k d * rowLogit k d r' r := by
    have h1 := softmax_target (k := k) hd ((r', 0), 0) r
    have h2 : (target k d ((r', 0), 0) : ZMod k → ℝ) = rowLogit k d r' := by
      funext i
      show d * ((if i = r' + 0 + 0 then 1 else 0) - (k : ℝ)⁻¹) = d * _
      rw [add_zero, add_zero]
    rw [h2] at h1
    exact h1
  have h1 := congrFun h r
  simp only [e, e'] at h1
  have h2 := mul_left_cancel₀ (gammaCoef_pos (k := k) hd).ne' (add_left_cancel h1)
  by_contra hne
  unfold rowLogit at h2
  rw [if_pos rfl, if_neg hne] at h2
  have := mul_left_cancel₀ hd.ne' h2
  linarith

/-- The centered logarithms of the softmax of centered logits. -/
theorem centeredLog_softmax {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ) (hl : ∑ a, l a = 0) :
    centeredLog (softmax l) = l := by
  funext a
  unfold centeredLog
  simp only [natcanc_log_softmax]
  have hc : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, hl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, zero_sub, neg_div,
    mul_div_cancel_left₀ _ hc]
  ring

theorem evenFn_sum : ∑ s, evenFn k s = 0 := by
  unfold evenFn
  rw [← Finset.mul_sum]
  have h := sum_ind (k := k) 0 fun _ => 1
  simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
  rw [h, inv_mul_cancel₀ k_pos.ne', sub_self, mul_zero]

theorem evenFn_neg (s : ZMod k) : evenFn k (-s) = evenFn k s := by
  unfold evenFn
  simp only [neg_eq_zero]

theorem evenFn_sq (hk : 2 ≤ k) : ∑ s, evenFn k s ^ 2 = k := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 := k_pos (k := k)
  have h1 : ∀ s, evenFn k s ^ 2 = ((k : ℝ) / Real.sqrt (k - 1)) ^ 2 *
      (((if s = 0 then 1 else 0) - (k : ℝ)⁻¹) * ((if s = 0 then 1 else 0) - (k : ℝ)⁻¹)) := fun s => by
    unfold evenFn
    ring
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.mul_sum, sum_ind, if_pos rfl]
  have h2 : ∑ s : ZMod k, ((if s = 0 then (1 : ℝ) else 0) - (k : ℝ)⁻¹) = 0 := by
    have h := sum_ind (k := k) 0 fun _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
    rw [h, inv_mul_cancel₀ hk0.ne', sub_self]
  rw [h2, mul_zero, sub_zero, div_pow, Real.sq_sqrt (by linarith)]
  have h3 : (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Each class is repeated `k` times. -/
theorem sum_classes (g : ZMod k → ℝ) : ∑ x : ZMod k × ZMod k, g (x.1 + x.2) = k * ∑ s, g s := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u : ZMod k, ∑ v, g (u + v) = ∑ s, g s := fun u =>
    Fintype.sum_equiv (Equiv.addLeft u) _ _ fun v => rfl
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- `E[f(s) f(c) (T_*)_0]` before the normalization. -/
theorem contrast_sum (hk : 2 ≤ k) (d : ℝ) : ∑ x : ZMod k × ZMod k, ∑ c, evenFn k (x.1 + x.2) * evenFn k c *
    rowLogit k d (x.1 + x.2 + c) 0 = k * (d * k) := by
  rw [sum_classes fun s => ∑ c, evenFn k s * evenFn k c * rowLogit k d (s + c) 0]
  congr 1
  have h1 : ∀ s, ∑ c, evenFn k s * evenFn k c * rowLogit k d (s + c) 0 = d * evenFn k s ^ 2 := by
    intro s
    have h2 : ∀ c, evenFn k s * evenFn k c * rowLogit k d (s + c) 0 =
        d * evenFn k s * (((if c = -s then 1 else 0) - (k : ℝ)⁻¹) * evenFn k c) := by
      intro c
      unfold rowLogit
      have h3 : (0 = s + c) ↔ (c = -s) := by rw [eq_comm, add_eq_zero_iff_neg_eq, eq_comm]
      simp only [h3]
      ring
    rw [Finset.sum_congr rfl fun c _ => h2 c, ← Finset.mul_sum, sum_ind, evenFn_sum, evenFn_neg]
    ring
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.mul_sum, evenFn_sq hk]

/-- The cyclic task with `h_s = d (e_s - ē)` and the upper logits `T_*`. -/
def rectTable (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) :
    RectTable (ZMod k) (ZMod k) (ZMod k) (ZMod k) (ZMod k) (ZMod k) where
  cls x := x.1 + x.2
  F s c := s + c
  p r := softmax (rowLogit k d r)
  q r := softmax (rowLogit k d r)
  p_pos _ := natcanc_softmax_pos _
  q_pos _ := natcanc_softmax_pos _
  p_sum _ := natcanc_sum_softmax _
  q_sum _ := natcanc_sum_softmax _
  lower_sep := rowLaw_injective hd
  family_sep := by
    intro s s' h
    have h1 := rowLaw_injective hd (congrFun h 0)
    simpa using h1
  upper_sep := rowLaw_injective hd
  ξ x := evenFn k (x.1 + x.2)
  ζ := evenFn k
  ℓ := EuclideanSpace.proj 0
  ξ_class := ⟨evenFn k, fun _ => rfl⟩
  ξ_left u := (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ => rfl).trans evenFn_sum
  ξ_right v := (Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl).trans evenFn_sum
  ξ_unit := by
    rw [sum_classes fun s => evenFn k s ^ 2, evenFn_sq hk, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  ζ_mean := evenFn_sum
  ζ_unit := by rw [evenFn_sq hk, ZMod.card]
  alpha_pos := by
    have hk0 := k_pos (k := k)
    have h1 : ∀ (x : ZMod k × ZMod k) (c : ZMod k), (EuclideanSpace.proj 0 : EuclideanSpace ℝ (ZMod k) →L[ℝ] ℝ)
        (cenLog (softmax (rowLogit k d (x.1 + x.2 + c)))) = rowLogit k d (x.1 + x.2 + c) 0 := fun x c =>
      congrFun (centeredLog_softmax _ (rowLogit_sum d _)) 0
    simp only [h1]
    rw [contrast_sum hk d, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    positivity

theorem rect_h (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) (x : ZMod k × ZMod k) :
    cval ((rectTable hk hd).h x) = rowLogit k d (x.1 + x.2) :=
  centeredLog_softmax _ (rowLogit_sum d _)

theorem rect_t (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) (x : ZMod k × ZMod k) (c : ZMod k) :
    cval ((rectTable hk hd).t x c) = rowLogit k d (x.1 + x.2 + c) :=
  centeredLog_softmax _ (rowLogit_sum d _)

theorem rect_alpha (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) : (rectTable hk hd).alphaStar = d / k := by
  have hk0 := k_pos (k := k)
  have h1 : ∀ (x : ZMod k × ZMod k) (c : ZMod k), (rectTable hk hd).ℓ ((rectTable hk hd).t x c) =
      rowLogit k d (x.1 + x.2 + c) 0 := fun x c => congrFun (rect_t hk hd x c) 0
  unfold RectTable.alphaStar RectTable.contrast
  simp only [h1]
  show (∑ x : ZMod k × ZMod k, ∑ c, evenFn k (x.1 + x.2) * evenFn k c * rowLogit k d (x.1 + x.2 + c) 0) / _ = _
  rw [contrast_sum hk d, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp
  ring

/-- `ξ` is an eigenvector of `H_* H_*^*` with the eigenvalue `k d²`. -/
theorem rect_gram (hk : 2 ≤ k) {d : ℝ} (hd : 0 < d) (x' : ZMod k × ZMod k) :
    ∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * gram (rectTable hk hd).h x x' =
      k * d ^ 2 * evenFn k (x'.1 + x'.2) := by
  have h1 : ∀ i, ∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * feat (rectTable hk hd).h x i =
      match i with
      | none => 0
      | some y => k * (d * evenFn k y) := by
    intro i
    cases i with
    | none =>
      show ∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * 1 = 0
      simp only [mul_one]
      rw [sum_classes (evenFn k), evenFn_sum, mul_zero]
    | some y =>
      show ∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * cval ((rectTable hk hd).h x) y = k * (d * evenFn k y)
      simp only [rect_h]
      rw [sum_classes fun s => evenFn k s * rowLogit k d s y]
      congr 1
      have h2 : ∀ s, evenFn k s * rowLogit k d s y =
          d * (((if s = y then 1 else 0) - (k : ℝ)⁻¹) * evenFn k s) := by
        intro s
        unfold rowLogit
        simp only [eq_comm (a := y)]
        ring
      rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.mul_sum, sum_ind, evenFn_sum]
      ring
  have h3 : ∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * gram (rectTable hk hd).h x x' =
      ∑ i, (∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * feat (rectTable hk hd).h x i) *
        feat (rectTable hk hd).h x' i := by
    unfold gram
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h3, Fintype.sum_option, h1 none, zero_mul, zero_add]
  have h4 : ∀ y, (∑ x : ZMod k × ZMod k, evenFn k (x.1 + x.2) * feat (rectTable hk hd).h x (some y)) *
      feat (rectTable hk hd).h x' (some y) =
        k * d ^ 2 * (((if y = x'.1 + x'.2 then 1 else 0) - (k : ℝ)⁻¹) * evenFn k y) := by
    intro y
    rw [h1 (some y)]
    show k * (d * evenFn k y) * cval ((rectTable hk hd).h x') y = _
    rw [rect_h]
    unfold rowLogit
    ring
  rw [Finset.sum_congr rfl fun y _ => h4 y, ← Finset.mul_sum, sum_ind, evenFn_sum, mul_zero, sub_zero]

theorem rect_beta (hk : 2 ≤ k) {d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ) :
    (rectTable hk hd).betaStar κ = κ ^ 2 / (k * d ^ 2 + κ ^ 2) * (rectTable hk hd).alphaStar := by
  have hk0 := k_pos (k := k)
  obtain ⟨T, hT⟩ : ∃ T, T = rectTable hk hd := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = k * d ^ 2 + κ ^ 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hξ : ∀ x, T.ξ x = evenFn k (x.1 + x.2) := fun x => by rw [hT]; rfl
  -- `ξ (H H* + κ²) = m ξ`
  have h1 : Matrix.vecMul T.ξ (ridge T.h κ) = m • T.ξ := by
    funext x'
    show ∑ x, T.ξ x * ridge T.h κ x x' = m * T.ξ x'
    have h2 : ∀ x, T.ξ x * ridge T.h κ x x' = T.ξ x * gram T.h x x' +
        if x = x' then κ ^ 2 * T.ξ x else 0 := by
      intro x
      unfold ridge
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
    simp only [hξ]
    rw [hT, rect_gram hk hd x', hm]
    ring
  have h2 : ∀ x', ∑ x, T.ξ x * (ridge T.h κ)⁻¹ x x' = m⁻¹ * T.ξ x' := by
    intro x'
    have h3 := congrArg (fun v => Matrix.vecMul v (ridge T.h κ)⁻¹) h1
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (ridge_det T.h hκ), Matrix.vecMul_one] at h3
    have h4 : T.ξ x' = m * ∑ x, T.ξ x * (ridge T.h κ)⁻¹ x x' := by
      refine (congrFun h3 x').trans ?_
      show ∑ x, m * T.ξ x * (ridge T.h κ)⁻¹ x x' = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    rw [h4, inv_mul_cancel_left₀ hm0.ne']
  rw [← hT, ← hm, RectTable.betaStar_eq]
  unfold RectTable.alphaStar RectTable.contrast
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨L, hL⟩ : ∃ L : cenSpace (ZMod k) →ₗ[ℝ] ℝ, L = T.ℓ.toLinearMap ∘ₗ (cenSpace (ZMod k)).subtype :=
    ⟨_, rfl⟩
  have hLv : ∀ v : cenSpace (ZMod k), T.ℓ v = L v := fun v => by rw [hL]; rfl
  simp only [hLv]
  have h5 : ∀ x, T.ξ x * T.ζ c * L (T.bypass κ x c) =
      ∑ x', κ ^ 2 * T.ζ c * L (T.t x' c) * (T.ξ x * (ridge T.h κ)⁻¹ x x') := by
    intro x
    unfold RectTable.bypass
    rw [map_smul, map_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun x _ => h5 x, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [← Finset.mul_sum, h2 x', div_eq_mul_inv]
  ring

end Cyclic

end
end LTIntRelease.LTInt.Ch5
