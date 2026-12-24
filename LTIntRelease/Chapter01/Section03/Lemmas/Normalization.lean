/- Helper lemmas of Section 1.3 for Propositions 37, 38 and Lemma 39: orthogonal matrices, the
normalizing map as the radial map of the Support, and the centering. -/
import LTIntRelease.Chapter01.Section03.Definitions
import LTIntRelease.Support.LTabs.A08.ExactNormalization

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs Matrix
noncomputable section

section Matrices

/-- The linear automorphism of `ℝ^d` given by an invertible matrix. -/
def glEquiv {d : ℕ} (C : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
  LinearEquiv.ofLinear (Matrix.mulVecLin (C : Matrix (Fin d) (Fin d) ℝ))
    (Matrix.mulVecLin ((C⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
        Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])

theorem matrix_eq_of_mulVec {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- A real matrix preserves the sum of squares of every vector iff it is orthogonal. -/
theorem orth_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (∀ x, ∑ j, (M *ᵥ x) j ^ 2 = ∑ j, x j ^ 2) ↔ Mᵀ * M = 1 := by
  constructor
  · intro h
    have hs : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x := fun x => by
      simpa [dotProduct, sq] using h x
    have hdot : ∀ x y, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
      intro x y
      have h1 := hs (x + y)
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at h1
      rw [hs x, hs y, dotProduct_comm (M *ᵥ y) (M *ᵥ x), dotProduct_comm y x] at h1
      linarith
    refine matrix_eq_of_mulVec _ _ fun y => ?_
    rw [Matrix.one_mulVec]
    have key : ∀ x, x ⬝ᵥ ((Mᵀ * M) *ᵥ y) = x ⬝ᵥ y := by
      intro x
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hdot]
    have hz : ((Mᵀ * M) *ᵥ y - y) ⬝ᵥ ((Mᵀ * M) *ᵥ y - y) = 0 := by
      conv_lhs => rw [dotProduct_sub]
      rw [key, sub_self]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)
  · intro h x
    calc ∑ j, (M *ᵥ x) j ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by simp [dotProduct, sq]
      _ = x ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ x)) := by
        rw [Matrix.dotProduct_mulVec x Mᵀ (M *ᵥ x), Matrix.vecMul_transpose]
      _ = x ⬝ᵥ x := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
      _ = ∑ j, x j ^ 2 := by simp [dotProduct, sq]

theorem meanSquare_eq_iff {d : ℕ} (hd : 0 < d) (x y : Fin d → ℝ) :
    A08.meanSquare x = A08.meanSquare y ↔ ∑ j, x j ^ 2 = ∑ j, y j ^ 2 := by
  unfold A08.meanSquare
  exact div_left_inj' (by positivity)

/-- The normalizing map `n_ε` of Definition 19 is the radial map of the Support for the mean
square. -/
theorem normMap_eq_radial (d : ℕ) (ε : ℝ) :
    (normMap ε : (Fin d → ℝ) → (Fin d → ℝ)) = A08.radial A08.meanSquare ε := by
  funext x k
  simp [normMap, A08.radial, A08.meanSquare, div_eq_inv_mul]

/-- A set is mapped onto itself by an automorphism iff the automorphism preserves membership
in both directions. -/
theorem image_eq_iff_mem {α : Type*} (f : α → α) (hinj : Function.Injective f)
    (hsurj : Function.Surjective f) (S : Set α) :
    f '' S = S ↔ ∀ y, f y ∈ S ↔ y ∈ S := by
  constructor
  · intro h y
    constructor
    · intro hy
      have h1 : f y ∈ f '' S := by rwa [h]
      obtain ⟨z, hz, hzy⟩ := h1
      rw [← hinj hzy]
      exact hz
    · intro hy
      have h1 : f y ∈ f '' S := Set.mem_image_of_mem f hy
      rwa [h] at h1
  · intro h
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (h z).2 hz
    · intro hy
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨z, (h z).1 hy, rfl⟩

end Matrices

section Rms

theorem rms_item1 (d : ℕ) (hd : 1 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    (∀ x : Fin d → ℝ, normMap ε ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap ε x) ↔
      (C' = C ∧ (C : Matrix (Fin d) (Fin d) ℝ)ᵀ * (C : Matrix (Fin d) (Fin d) ℝ) = 1) := by
  have hd0 : 0 < d := hd
  obtain ⟨hq, hp, hhom⟩ := A08.mean_square_properties hd0
  have h2 : ∀ x, A08.meanSquare ((2 : ℝ) • x) = 4 * A08.meanSquare x := fun x => by
    rw [hhom]; norm_num
  have key := A08.radial_pos_iff A08.meanSquare ε hε hq h2 (glEquiv C) (glEquiv C')
  have e1 : (∀ x : Fin d → ℝ, normMap ε ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap ε x) ↔
      ∀ x, A08.radial A08.meanSquare ε (glEquiv C x) =
        glEquiv C' (A08.radial A08.meanSquare ε x) := by
    rw [normMap_eq_radial]
    exact Iff.rfl
  rw [e1, key]
  constructor
  · rintro ⟨hCC, hn⟩
    refine ⟨?_, ?_⟩
    · have : (C' : Matrix (Fin d) (Fin d) ℝ) = C :=
        matrix_eq_of_mulVec _ _ fun x => (DFunLike.congr_fun hCC x).symm
      exact Units.ext this
    · rw [← orth_iff]
      intro x
      exact (meanSquare_eq_iff hd0 _ _).1 (hn x)
  · rintro ⟨rfl, ho⟩
    exact ⟨rfl, fun x => (meanSquare_eq_iff hd0 _ _).2 ((orth_iff _).2 ho x)⟩

theorem rms_item2 (d : ℕ) (hd : 1 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (∀ x : Fin d → ℝ, x ≠ 0 → normMap 0 ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 x) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ Q : Matrix (Fin d) (Fin d) ℝ, Qᵀ * Q = 1 ∧
        (C : Matrix (Fin d) (Fin d) ℝ) = lam • Q ∧ (C' : Matrix (Fin d) (Fin d) ℝ) = Q := by
  have hd0 : 0 < d := hd
  obtain ⟨hq, hp, hhom⟩ := A08.mean_square_properties hd0
  have hne : ∃ x : Fin d → ℝ, x ≠ 0 :=
    ⟨Pi.single ⟨0, hd0⟩ 1, fun h => by
      have := congrFun h ⟨0, hd0⟩
      simp at this⟩
  have key := A08.rms_zero_iff A08.meanSquare (glEquiv C) (glEquiv C') hne hq hp hhom
  have e1 : (∀ x : Fin d → ℝ, x ≠ 0 → normMap 0 ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 x) ↔
      ∀ x, x ≠ 0 → A08.radial A08.meanSquare 0 (glEquiv C x) =
        glEquiv C' (A08.radial A08.meanSquare 0 x) := by
    rw [normMap_eq_radial]
    exact Iff.rfl
  rw [e1, key]
  constructor
  · rintro ⟨a, ha, hC, hn⟩
    refine ⟨a, ha, (C' : Matrix (Fin d) (Fin d) ℝ), ?_, ?_, rfl⟩
    · rw [← orth_iff]
      intro x
      exact (meanSquare_eq_iff hd0 _ _).1 (hn x)
    · apply matrix_eq_of_mulVec
      intro x
      rw [Matrix.smul_mulVec_assoc]
      exact hC x
  · rintro ⟨lam, hl, Q, hQ, hC, hC'⟩
    refine ⟨lam, hl, fun x => ?_, fun x => ?_⟩
    · show (C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = lam • ((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)
      rw [hC, hC', Matrix.smul_mulVec_assoc]
    · apply (meanSquare_eq_iff hd0 _ _).2
      show ∑ j, (((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) j) ^ 2 = ∑ j, (x j) ^ 2
      rw [hC']
      exact (orth_iff Q).2 hQ x

end Rms

section Centering

theorem centeringMatrix_mulVec (d : ℕ) (x : Fin d → ℝ) :
    centeringMatrix d *ᵥ x = A08.centerProjection d x := by
  ext i
  rw [centeringMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec_assoc]
  simp [Matrix.mulVec, dotProduct, A08.centerProjection, Finset.mul_sum, div_eq_inv_mul]

theorem centering_eq_projection (d : ℕ) (x : Fin d → ℝ) :
    centering d x = A08.centerProjection d x :=
  centeringMatrix_mulVec d x

theorem mem_centeredSpace_iff (d : ℕ) (y : Fin d → ℝ) :
    y ∈ centeredSpace d ↔ y ∈ LinearMap.range (A08.centerProjection d) := by
  simp only [centeredSpace, Set.mem_range, LinearMap.mem_range, centering_eq_projection]

theorem ln_item1 (d : ℕ) (hd : 1 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ) (ε : ℝ)
    (hε : 0 < ε) :
    (∀ x : Fin d → ℝ, normMap ε (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap ε (centering d x)) ↔
      (centeringMatrix d * (C : Matrix (Fin d) (Fin d) ℝ) =
          (C' : Matrix (Fin d) (Fin d) ℝ) * centeringMatrix d ∧
        (∀ y ∈ centeredSpace d, (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y ∈ centeredSpace d) ∧
        ∀ y ∈ centeredSpace d, ∑ j, (((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) j) ^ 2 =
          ∑ j, (y j) ^ 2) := by
  have hd0 : 0 < d := hd
  obtain ⟨hq, hp, hhom⟩ := A08.mean_square_properties hd0
  have h2 : ∀ x, A08.meanSquare ((2 : ℝ) • x) = 4 * A08.meanSquare x := fun x => by
    rw [hhom]; norm_num
  have key := A08.centered_positive_iff (A08.centerProjection d) (glEquiv C) (glEquiv C')
    A08.meanSquare ε hε hq h2
  have e1 : (∀ x : Fin d → ℝ, normMap ε (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
        (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap ε (centering d x)) ↔
      ∀ x, A08.radial A08.meanSquare ε (A08.centerProjection d (glEquiv C x)) =
        glEquiv C' (A08.radial A08.meanSquare ε (A08.centerProjection d x)) := by
    rw [normMap_eq_radial]
    simp only [centering_eq_projection]
    exact Iff.rfl
  rw [e1, key]
  have hPC : centeringMatrix d * (C : Matrix (Fin d) (Fin d) ℝ) =
      (C' : Matrix (Fin d) (Fin d) ℝ) * centeringMatrix d ↔
      ∀ x, A08.centerProjection d (glEquiv C x) = glEquiv C' (A08.centerProjection d x) := by
    constructor
    · intro h x
      have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M *ᵥ x) h
      simp only [← Matrix.mulVec_mulVec, centeringMatrix_mulVec] at this
      exact this
    · intro h
      apply matrix_eq_of_mulVec
      intro x
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, centeringMatrix_mulVec,
        centeringMatrix_mulVec]
      exact h x
  constructor
  · rintro ⟨hA, hB, hN⟩
    refine ⟨hPC.2 hA, fun y hy => ?_, fun y hy => ?_⟩
    · rw [mem_centeredSpace_iff] at hy ⊢
      exact (hB y).2 hy
    · rw [mem_centeredSpace_iff] at hy
      exact (meanSquare_eq_iff hd0 _ _).1 (hN y hy)
  · rintro ⟨hM, hF, hS⟩
    have hA := hPC.1 hM
    refine ⟨hA, fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨x0, hx0⟩ := LinearMap.mem_range.1 hy
      obtain ⟨u, rfl⟩ : ∃ u, glEquiv C u = x0 := ⟨(glEquiv C).symm x0, by simp⟩
      rw [hA u] at hx0
      exact ⟨u, (glEquiv C').injective hx0⟩
    · have := hF y ((mem_centeredSpace_iff d y).2 hy)
      exact (mem_centeredSpace_iff d _).1 this
    · exact (meanSquare_eq_iff hd0 _ _).2 (hS y ((mem_centeredSpace_iff d y).2 hy))

theorem ln_item2 (d : ℕ) (hd : 2 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hdom : ∀ x : Fin d → ℝ, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = 0 ↔
      centering d x = 0) :
    (∀ x : Fin d → ℝ, centering d x ≠ 0 →
        normMap 0 (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
          (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 (centering d x)) ↔
      ((fun x => (C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' meanSpace d = meanSpace d ∧
        (fun x => (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' centeredSpace d = centeredSpace d ∧
        ∃ lam : ℝ, 0 < lam ∧
          (∀ y ∈ centeredSpace d, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) =
            lam • ((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y)) ∧
          ∀ y ∈ centeredSpace d, ∑ j, (((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) j) ^ 2 =
            ∑ j, (y j) ^ 2) := by
  have hd0 : 0 < d := by omega
  obtain ⟨hq, hp, hhom⟩ := A08.mean_square_properties hd0
  have proj : ∀ x, A08.centerProjection d (A08.centerProjection d x) =
      A08.centerProjection d x := A08.center_idempotent hd0
  have hne := A08.centered_nontrivial hd
  have key := A08.centered_zero_iff (A08.centerProjection d) (glEquiv C) (glEquiv C') proj hne
    A08.meanSquare hq hp hhom
  have hk : ∀ x, A08.centerProjection d (glEquiv C x) = 0 ↔ A08.centerProjection d x = 0 := by
    intro x
    simpa only [centering_eq_projection] using hdom x
  have e1 : (∀ x : Fin d → ℝ, centering d x ≠ 0 →
        normMap 0 (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
          (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 (centering d x)) ↔
      ∀ x, A08.centerProjection d x ≠ 0 →
        A08.radial A08.meanSquare 0 (A08.centerProjection d (glEquiv C x)) =
          glEquiv C' (A08.radial A08.meanSquare 0 (A08.centerProjection d x)) := by
    rw [normMap_eq_radial]
    simp only [centering_eq_projection]
    exact Iff.rfl
  rw [e1]
  have key' : (∀ x, A08.centerProjection d x ≠ 0 →
        A08.radial A08.meanSquare 0 (A08.centerProjection d (glEquiv C x)) =
          glEquiv C' (A08.radial A08.meanSquare 0 (A08.centerProjection d x))) ↔
      ((∀ y, glEquiv C' y ∈ LinearMap.range (A08.centerProjection d) ↔
          y ∈ LinearMap.range (A08.centerProjection d)) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ y ∈ LinearMap.range (A08.centerProjection d),
          A08.centerProjection d (glEquiv C y) = a • glEquiv C' y ∧
            A08.meanSquare (glEquiv C' y) = A08.meanSquare y) := by
    constructor
    · intro h
      have := key.1 ⟨hk, h⟩
      exact ⟨this.2.1, this.2.2⟩
    · rintro ⟨hB, hex⟩
      exact (key.2 ⟨hk, hB, hex⟩).2
  rw [key']
  have hL : (fun x => (C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' meanSpace d = meanSpace d :=
    (image_eq_iff_mem _ (glEquiv C).injective (glEquiv C).surjective _).2 (fun y => hdom y)
  have hE : ((fun x => (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' centeredSpace d =
        centeredSpace d) ↔ ∀ y, glEquiv C' y ∈ LinearMap.range (A08.centerProjection d) ↔
          y ∈ LinearMap.range (A08.centerProjection d) := by
    refine (image_eq_iff_mem _ (glEquiv C').injective (glEquiv C').surjective _).trans ?_
    simp only [mem_centeredSpace_iff]
  constructor
  · rintro ⟨hB, a, ha, hq'⟩
    refine ⟨hL, hE.2 hB, a, ha, fun y hy => ?_, fun y hy => ?_⟩
    · rw [centering_eq_projection]
      exact (hq' y ((mem_centeredSpace_iff d y).1 hy)).1
    · exact (meanSquare_eq_iff hd0 _ _).1 (hq' y ((mem_centeredSpace_iff d y).1 hy)).2
  · rintro ⟨-, hE', a, ha, h1, h2⟩
    refine ⟨hE.1 hE', a, ha, fun y hy => ⟨?_, ?_⟩⟩
    · have := h1 y ((mem_centeredSpace_iff d y).2 hy)
      rw [centering_eq_projection] at this
      exact this
    · exact (meanSquare_eq_iff hd0 _ _).2 (h2 y ((mem_centeredSpace_iff d y).2 hy))

/-- Item 2 of Proposition 38 with the preservation of the domain `Px ≠ 0` inside the equivalence:
the domain is preserved in both directions and the equality holds on it exactly when the criterion
holds (the criterion itself contains `C(L) = L`, which is the preservation of the domain). -/
theorem ln_item2_iff (d : ℕ) (hd : 2 ≤ d) (C C' : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (((∀ x : Fin d → ℝ, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = 0 ↔
        centering d x = 0) ∧
      ∀ x : Fin d → ℝ, centering d x ≠ 0 →
        normMap 0 (centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) =
          (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ normMap 0 (centering d x)) ↔
      ((fun x => (C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' meanSpace d = meanSpace d ∧
        (fun x => (C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) '' centeredSpace d = centeredSpace d ∧
        ∃ lam : ℝ, 0 < lam ∧
          (∀ y ∈ centeredSpace d, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) =
            lam • ((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y)) ∧
          ∀ y ∈ centeredSpace d, ∑ j, (((C' : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) j) ^ 2 =
            ∑ j, (y j) ^ 2)) := by
  constructor
  · rintro ⟨hdom, h⟩
    exact (ln_item2 d hd C C' hdom).1 h
  · intro h
    have hdom : ∀ x : Fin d → ℝ, centering d ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = 0 ↔
        centering d x = 0 :=
      (image_eq_iff_mem _ (glEquiv C).injective (glEquiv C).surjective _).1 h.1
    exact ⟨hdom, (ln_item2 d hd C C' hdom).2 h⟩

theorem ln_item3 (d : ℕ) (hd : d = 1) :
    {x : Fin d → ℝ | centering d x ≠ 0} = ∅ := by
  subst hd
  simp only [centering_eq_projection]
  exact A08.centered_one_empty

end Centering

section Attention

/-- The equality of the aggregates is equivalent to the displayed identity, for arbitrary weights. -/
theorem aggregate_iff {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℝ V] (a a' : J → ℝ)
    (v v' : J → V) :
    (∑ j, a' j • v' j = ∑ j, a j • v j) ↔
      ∑ j, a' j • (v' j - v j) = -∑ j, (a' j - a j) • v j := by
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
  rw [neg_sub, sub_left_inj]

theorem weights_eq_iff {J : Type*} [Fintype J] [Nonempty J] (w w' : J → ℝ)
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j) :
    (∀ j, w' j / ∑ i, w' i = w j / ∑ i, w i) ↔ ∃ κ : ℝ, 0 < κ ∧ ∀ j, w' j = κ * w j := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hW' : 0 < ∑ i, w' i := Finset.sum_pos (fun i _ => hw' i) Finset.univ_nonempty
  constructor
  · intro h
    refine ⟨(∑ i, w' i) / ∑ i, w i, div_pos hW' hW, fun j => ?_⟩
    have hj := h j
    field_simp at hj ⊢
    linarith
  · rintro ⟨κ, hκ, h⟩
    have hs : ∑ i, w' i = κ * ∑ i, w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => h i
    intro j
    rw [h j, hs]
    field_simp
    ring

theorem proportional_iff_log_shift {J : Type*} (w w' : J → ℝ)
    (hw : ∀ j, 0 < w j) (hw' : ∀ j, 0 < w' j) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ j, w' j = κ * w j) ↔ ∃ c : ℝ, ∀ j, Real.log (w' j) = Real.log (w j) + c := by
  constructor
  · rintro ⟨κ, hκ, h⟩
    refine ⟨Real.log κ, fun j => ?_⟩
    rw [h j, Real.log_mul hκ.ne' (hw j).ne', add_comm]
  · rintro ⟨c, h⟩
    refine ⟨Real.exp c, Real.exp_pos c, fun j => ?_⟩
    have := h j
    calc w' j = Real.exp (Real.log (w' j)) := (Real.exp_log (hw' j)).symm
      _ = Real.exp (Real.log (w j) + c) := by rw [this]
      _ = Real.exp c * w j := by rw [Real.exp_add, Real.exp_log (hw j), mul_comm]

theorem contragredient_dot {d : ℕ} (C : Matrix.GeneralLinearGroup (Fin d) ℝ) (q k : Fin d → ℝ) :
    ((C : Matrix (Fin d) (Fin d) ℝ) *ᵥ q) ⬝ᵥ
        ((((C⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ k) =
      q ⬝ᵥ k := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Units.inv_mul,
    Matrix.one_mulVec]

end Attention

end
end LTIntRelease.LTInt.Ch1
