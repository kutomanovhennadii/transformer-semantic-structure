/- Helper lemmas of Section 3.4 (Chapter 3), Proposition 274 (saturation of the group of shifts) and
Proposition 275 (shifts with nested denominators). -/
import LTIntRelease.Chapter03.Section04.Definitions
import LTIntRelease.Chapter04.Core.Saturation

namespace LTIntRelease.LTInt.Ch3
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
universe u v w

section Saturation
variable {n : ℕ} {H : Type u} [AddCommGroup H] [Module ℝ H]

theorem tupleAction_add (B : Matrix.GeneralLinearGroup (Fin n) ℝ) (a b : Fin n → H) :
    tupleAction B (a + b) = tupleAction B a + tupleAction B b := by
  funext i
  simp [tupleAction, smul_add, Finset.sum_add_distrib]

theorem tupleAction_smul (B : Matrix.GeneralLinearGroup (Fin n) ℝ) (c : ℝ) (a : Fin n → H) :
    tupleAction B (c • a) = c • tupleAction B a := by
  funext i
  simp only [tupleAction, Equiv.coe_fn_mk, Pi.smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem translation_conj (B : Matrix.GeneralLinearGroup (Fin n) ℝ) (a : Fin n → H) :
    tupleAction B * translation a * (tupleAction B)⁻¹ = translation (tupleAction B a) := by
  ext m : 1
  have h : tupleAction B ((tupleAction B)⁻¹ m + a) =
      tupleAction B ((tupleAction B)⁻¹ m) + tupleAction B a := tupleAction_add B _ _
  simp only [Equiv.Perm.mul_apply, translation, Equiv.coe_addRight]
  rw [h]
  simp

theorem translation_add (a b : Fin n → H) :
    translation (a + b) = translation a * translation b := by
  ext m : 1
  simp only [Equiv.Perm.mul_apply, translation, Equiv.coe_addRight]
  abel

theorem translation_zero : translation (0 : Fin n → H) = 1 := by
  ext m : 1
  simp [translation]

/-- Proposition 274, item 1. -/
theorem translation_mem_generated (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (A : Submodule ℝ (Fin n → H)) :
    ∀ t ∈ saturationSpace G A, translation t ∈ generatedShiftGroup G A := by
  have key : ∀ t ∈ saturationSpace G A, ∀ c : ℝ,
      translation (c • t) ∈ generatedShiftGroup G A := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, a, ha, rfl⟩ := hx
      intro c
      have h1 : translation (c • tupleAction B a) =
          tupleAction B * translation (c • a) * (tupleAction B)⁻¹ := by
        rw [translation_conj, tupleAction_smul]
      rw [h1]
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) (Subgroup.inv_mem _ ?_)
      · exact Subgroup.subset_closure (Or.inl ⟨B, hB, rfl⟩)
      · exact Subgroup.subset_closure (Or.inr ⟨c • a, A.smul_mem c ha, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl ⟨B, hB, rfl⟩)
    | zero =>
      intro c
      rw [smul_zero, translation_zero]
      exact Subgroup.one_mem _
    | add x y _ _ hx hy =>
      intro c
      rw [smul_add, translation_add]
      exact Subgroup.mul_mem _ (hx c) (hy c)
    | smul a x _ hx =>
      intro c
      rw [smul_smul]
      exact hx (c * a)
  intro t ht
  have := key t ht 1
  rwa [one_smul] at this

/-- The invertible lower triangular matrices are the lower triangular coefficient matrices of the
chapter 4 library with nonzero diagonal. -/
theorem saturationSpace_lower_eq (A : Submodule ℝ (Fin n → H)) :
    saturationSpace (lowerTriangularGroup n) A = P03.mixOrbitSpan A := by
  unfold saturationSpace P03.mixOrbitSpan
  congr 1
  ext t
  constructor
  · rintro ⟨B, hB, a, ha, rfl⟩
    refine ⟨fun i j => (B : Matrix (Fin n) (Fin n) ℝ) i j, a, ⟨?_, ?_⟩, ha, rfl⟩
    · intro i j hij
      exact hB (OrderDual.toDual_lt_toDual.2 hij)
    · intro i
      have hdet : (B : Matrix (Fin n) (Fin n) ℝ).det =
          ∏ i, (B : Matrix (Fin n) (Fin n) ℝ) i i :=
        Matrix.det_of_lowerTriangular _ hB
      have hu : (B : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
        (Matrix.isUnits_det_units B).ne_zero
      rw [hdet] at hu
      exact (Finset.prod_ne_zero_iff.1 hu) i (Finset.mem_univ _)
  · rintro ⟨B, a, ⟨hlow, hdiag⟩, ha, rfl⟩
    let Bm : Matrix (Fin n) (Fin n) ℝ := Matrix.of B
    have hbt : Bm.BlockTriangular OrderDual.toDual := fun i j hij =>
      hlow i j (OrderDual.toDual_lt_toDual.1 hij)
    have hdet : Bm.det = ∏ i, Bm i i := Matrix.det_of_lowerTriangular _ hbt
    have hu : IsUnit Bm := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag i
    refine ⟨hu.unit, hbt, a, ha, ?_⟩
    funext i
    simp [tupleAction, P03.causalMix, IsUnit.unit_spec, Bm]

/-- Proposition 274, item 2 (the shape of the span of the transfers). -/
theorem transferSpan_eq_pi (A : Submodule ℝ (Fin n → H)) :
    P03.transferSpan A = Submodule.pi Set.univ (pastProjections A) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro y ⟨i, j, x, hji, hx, rfl⟩
    intro k _
    by_cases hk : k = i
    · subst hk
      have : P03.coordinateTransfer k j x k = x j := by simp [P03.coordinateTransfer]
      rw [this]
      have hle : A.map (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => H) j) ≤
          pastProjections A k :=
        le_iSup (fun j : {j : Fin n // j ≤ k} =>
          A.map (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => H) j.1)) ⟨j, hji⟩
      exact hle ⟨x, hx, rfl⟩
    · have : P03.coordinateTransfer i j x k = 0 := by simp [P03.coordinateTransfer, hk]
      rw [this]
      exact Submodule.zero_mem _
  · intro t ht
    have hsum : t = ∑ i, (Pi.single i (t i) : Fin n → H) := (Finset.univ_sum_single t).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hti : t i ∈ pastProjections A i := ht i (Set.mem_univ i)
    refine Submodule.iSup_induction (fun j : {j : Fin n // j ≤ i} =>
      A.map (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => H) j.1))
      (motive := fun x => (Pi.single i x : Fin n → H) ∈ P03.transferSpan A) hti ?_ ?_ ?_
    · rintro ⟨j, hji⟩ x ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨i, j, a, hji, ha, ?_⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp [P03.coordinateTransfer]
      · simp [P03.coordinateTransfer, Pi.single_apply, hk]
    · simp
    · intro x y hx hy
      rw [Pi.single_add]
      exact Submodule.add_mem _ hx hy

/-- Proposition 274, item 2. -/
theorem saturationSpace_lower (A : Submodule ℝ (Fin n → H)) :
    saturationSpace (lowerTriangularGroup n) A = Submodule.pi Set.univ (pastProjections A) := by
  rw [saturationSpace_lower_eq, P03.causal_saturation_eq, transferSpan_eq_pi]

end Saturation

section Nested
variable {n : ℕ} {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The membership in the span of the image of a set of positions by coefficients. -/
theorem mem_span_image_iff (m : Fin n → H) (s : Set (Fin n)) (x : H) :
    x ∈ Submodule.span ℝ (m '' s) ↔
      ∃ c : Fin n → ℝ, (∀ j, j ∉ s → c j = 0) ∧ x = ∑ j, c j • m j := by
  rw [Finsupp.mem_span_image_iff_linearCombination]
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l, fun j hj => ?_, ?_⟩
    · by_contra h
      exact hj (hl (Finsupp.mem_support_iff.2 h))
    · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
    · intro j hj
      by_contra h
      exact (Finsupp.mem_support_iff.1 hj) (hc j h)
    · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      rfl

/-- The row of the matrix of the orbit: if the flags agree, the `i`-th tuple of the second family is
`∑_{j ≤ i} c_j m_j + f` with `f ∈ D_i` and a nonzero coefficient `c_i`. -/
theorem exists_row (D : Fin n → Submodule ℝ H) (hD : Monotone D) (m m' : Fin n → H)
    (h : ∀ i : Fin n, D i ⊔ Submodule.span ℝ (m '' Set.Iic i) =
        D i ⊔ Submodule.span ℝ (m' '' Set.Iic i)) (i : Fin n) :
    ∃ c : Fin n → ℝ, (∀ j, i < j → c j = 0) ∧ c i ≠ 0 ∧ ∃ f ∈ D i, m' i = ∑ j, c j • m j + f := by
  classical
  -- the span of the earlier elements
  set G : Submodule ℝ H := D i ⊔ Submodule.span ℝ (m '' Set.Iio i) with hG
  have hIic : (m '' Set.Iic i) = insert (m i) (m '' Set.Iio i) := by
    rw [← Set.Iio_insert, Set.image_insert_eq]
  have hF : D i ⊔ Submodule.span ℝ (m '' Set.Iic i) = G ⊔ Submodule.span ℝ {m i} := by
    rw [hIic, Submodule.span_insert, hG]
    ac_rfl
  -- the earlier elements of the first family lie in `G' = D_i ⊔ span (m' '' Iio i)` and conversely
  have hGeq : G = D i ⊔ Submodule.span ℝ (m' '' Set.Iio i) := by
    have key : ∀ (a b : Fin n → H),
        (∀ k : Fin n, D k ⊔ Submodule.span ℝ (a '' Set.Iic k) =
          D k ⊔ Submodule.span ℝ (b '' Set.Iic k)) →
        D i ⊔ Submodule.span ℝ (a '' Set.Iio i) ≤ D i ⊔ Submodule.span ℝ (b '' Set.Iio i) := by
      intro a b hab
      apply sup_le le_sup_left
      apply Submodule.span_le.2
      rintro _ ⟨j, hj, rfl⟩
      have hmem : a j ∈ D j ⊔ Submodule.span ℝ (b '' Set.Iic j) := by
        rw [← hab j]
        exact Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl)))
      have hle : D j ⊔ Submodule.span ℝ (b '' Set.Iic j) ≤
          D i ⊔ Submodule.span ℝ (b '' Set.Iio i) :=
        sup_le_sup (hD hj.le) (Submodule.span_mono (Set.image_mono fun k hk =>
          Set.mem_Iio.2 (lt_of_le_of_lt (Set.mem_Iic.1 hk) hj)))
      exact hle hmem
    exact le_antisymm (key m m' h) (key m' m fun k => (h k).symm)
  have hmem' : m' i ∈ G ⊔ Submodule.span ℝ {m i} := by
    rw [← hF, h i]
    exact Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl)))
  obtain ⟨g, hg, w, hw, hgw⟩ := Submodule.mem_sup.1 hmem'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
  by_cases hmG : m i ∈ G
  · -- `m_i ∈ G`: then also `m'_i ∈ G`; take the coefficient `1`
    have hm'G : m' i ∈ G := by
      rw [← hgw]
      exact Submodule.add_mem _ hg (Submodule.smul_mem _ _ hmG)
    have hdiff : m' i - m i ∈ G := Submodule.sub_mem _ hm'G hmG
    obtain ⟨d, hd, s, hs, hds⟩ := Submodule.mem_sup.1 hdiff
    obtain ⟨c₀, hc₀, rfl⟩ := (mem_span_image_iff m (Set.Iio i) s).1 hs
    refine ⟨c₀ + Pi.single i 1, fun j hj => ?_, ?_, d, hd, ?_⟩
    · have h1 : c₀ j = 0 := hc₀ j (fun hh => absurd (lt_trans hh hj) (lt_irrefl _))
      have hne : j ≠ i := ne_of_gt hj
      simp [h1, Pi.single_apply, hne]
    · have h1 : c₀ i = 0 := hc₀ i (fun hh => lt_irrefl i hh)
      simp [h1]
    · have : m' i = (m' i - m i) + m i := by abel
      rw [this, ← hds]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      simp [Pi.single_apply]
      abel
  · -- `m_i ∉ G`: the coefficient `b` is nonzero
    have hb : b ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hgw
      have hm'G : m' i ∈ G := by rw [← hgw]; exact hg
      -- then `F_i = G`, so `m_i ∈ G`
      apply hmG
      have : m i ∈ D i ⊔ Submodule.span ℝ (m '' Set.Iic i) :=
        Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl)))
      rw [h i] at this
      have hle : D i ⊔ Submodule.span ℝ (m' '' Set.Iic i) ≤ G := by
        apply sup_le
        · exact le_sup_left
        · apply Submodule.span_le.2
          rintro _ ⟨j, hj, rfl⟩
          rcases (Set.mem_Iic.1 hj).lt_or_eq with hj | rfl
          · rw [hGeq]
            exact Submodule.mem_sup_right
              (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iio.2 hj)))
          · exact hm'G
      exact hle this
    have hgG : g ∈ D i ⊔ Submodule.span ℝ (m '' Set.Iio i) := hg
    obtain ⟨d, hd, s, hs, hds⟩ := Submodule.mem_sup.1 hgG
    obtain ⟨c₀, hc₀, rfl⟩ := (mem_span_image_iff m (Set.Iio i) s).1 hs
    refine ⟨c₀ + Pi.single i b, fun j hj => ?_, ?_, d, hd, ?_⟩
    · have h1 : c₀ j = 0 := hc₀ j (fun hh => absurd (lt_trans hh hj) (lt_irrefl _))
      have hne : j ≠ i := ne_of_gt hj
      simp [h1, Pi.single_apply, hne]
    · have h1 : c₀ i = 0 := hc₀ i (fun hh => lt_irrefl i hh)
      simp [h1, hb]
    · rw [← hgw, ← hds]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      simp [Pi.single_apply]
      abel

/-- Proposition 275, sufficiency. -/
theorem nested_exists_of_flags (D : Fin n → Submodule ℝ H) (hD : Monotone D) (m m' : Fin n → H)
    (h : ∀ i : Fin n, D i ⊔ Submodule.span ℝ (m '' Set.Iic i) =
        D i ⊔ Submodule.span ℝ (m' '' Set.Iic i)) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.BlockTriangular OrderDual.toDual ∧ IsUnit B.det ∧
        ∃ f : Fin n → H, (∀ i, f i ∈ D i) ∧
          ∀ i, m' i = ∑ j ∈ Finset.Iic i, B i j • m j + f i := by
  classical
  choose c hc0 hci f hfD hf using exists_row D hD m m' h
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => c i j
  have hbt : B.BlockTriangular OrderDual.toDual := fun i j hij =>
    hc0 i j (OrderDual.toDual_lt_toDual.1 hij)
  refine ⟨B, hbt, ?_, f, hfD, fun i => ?_⟩
  · have hdet : B.det = ∏ i, B i i := Matrix.det_of_lowerTriangular _ hbt
    rw [hdet, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  · rw [hf i]
    congr 1
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
    have : i < j := by simpa using hj
    simp [B, hc0 i j this]

/-- Proposition 275, necessity. -/
theorem nested_flags_of_exists (D : Fin n → Submodule ℝ H) (hD : Monotone D) (m m' : Fin n → H)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.BlockTriangular OrderDual.toDual) (hu : IsUnit B.det)
    (f : Fin n → H) (hf : ∀ i, f i ∈ D i)
    (h : ∀ i, m' i = ∑ j ∈ Finset.Iic i, B i j • m j + f i) (i : Fin n) :
    D i ⊔ Submodule.span ℝ (m '' Set.Iic i) = D i ⊔ Submodule.span ℝ (m' '' Set.Iic i) := by
  classical
  have hdet : B.det = ∏ i, B i i := Matrix.det_of_lowerTriangular _ hB
  have hdiag : ∀ i, B i i ≠ 0 := fun i => by
    have := hu.ne_zero
    rw [hdet] at this
    exact (Finset.prod_ne_zero_iff.1 this) i (Finset.mem_univ _)
  -- `m'_j ∈ D_j ⊔ span (m '' Iic j)`
  have h1 : ∀ j, m' j ∈ D j ⊔ Submodule.span ℝ (m '' Set.Iic j) := by
    intro j
    rw [h j]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left (hf j))
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_, rfl⟩)
    simpa using hk
  -- monotonicity of the spaces
  have hmono : ∀ (a : Fin n → H) {j i : Fin n}, j ≤ i →
      D j ⊔ Submodule.span ℝ (a '' Set.Iic j) ≤ D i ⊔ Submodule.span ℝ (a '' Set.Iic i) :=
    fun a j i hji => sup_le_sup (hD hji) (Submodule.span_mono (Set.image_mono fun k hk => hk.trans hji))
  -- `m_j ∈ D_j ⊔ span (m' '' Iic j)` by strong induction
  have h2 : ∀ j, m j ∈ D j ⊔ Submodule.span ℝ (m' '' Set.Iic j) := by
    intro j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      have hsum : ∑ k ∈ Finset.Iic j, B j k • m k =
          B j j • m j + ∑ k ∈ Finset.Iio j, B j k • m k := by
        rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
      have hrest : ∑ k ∈ Finset.Iio j, B j k • m k ∈ D j ⊔ Submodule.span ℝ (m' '' Set.Iic j) := by
        refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        have hkj : k < j := by simpa using hk
        exact hmono m' hkj.le (ih k hkj)
      have hm'j : m' j ∈ D j ⊔ Submodule.span ℝ (m' '' Set.Iic j) :=
        Submodule.mem_sup_right
          (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_Iic.2 le_rfl)))
      have hfj : f j ∈ D j ⊔ Submodule.span ℝ (m' '' Set.Iic j) := Submodule.mem_sup_left (hf j)
      have hcalc : m j = (B j j)⁻¹ • (m' j - f j - ∑ k ∈ Finset.Iio j, B j k • m k) := by
        have := h j
        rw [hsum] at this
        have e : m' j - f j - ∑ k ∈ Finset.Iio j, B j k • m k = B j j • m j := by
          rw [this]; abel
        rw [e, smul_smul, inv_mul_cancel₀ (hdiag j), one_smul]
      rw [hcalc]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hm'j hfj) hrest)
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    exact hmono m' hj (h2 j)
  · apply sup_le le_sup_left
    apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    exact hmono m hj (h1 j)

end Nested

end

end LTIntRelease.LTInt.Ch3
