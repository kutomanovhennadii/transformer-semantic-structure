/- Lemmas of Section 3.7 (Chapter 3): the second item of Theorem 302. A recoding with the residual map `A`
conjugates the family `𝓕(G)` by `A`; conversely, if the family is conjugated by a map of the stabilizer, the
gauges of the vertices are recovered from the kernels, the images and the compositions (Theorem 256). -/
import Mathlib
import LTIntRelease.Chapter03.Section03.Lemmas
import LTIntRelease.Chapter03.Section04.Lemmas.Joint
import LTIntRelease.Chapter03.Section07.Lemmas.Rigidity

namespace LTIntRelease.LTInt.Ch3
open Matrix
noncomputable section

lemma mulVec_ext_rect {m n : ℕ} {M N : Matrix (Fin m) (Fin n) ℝ} (h : ∀ x, M *ᵥ x = N *ᵥ x) :
    M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

lemma toMatrix'_mulVec' {m n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (x : Fin n → ℝ) :
    LinearMap.toMatrix' f *ᵥ x = f x := by
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

lemma gl_inv_mulVec {d : ℕ} (A : ResGL d) (x : Fin d → ℝ) : A⁻¹.1 *ᵥ (A.1 *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

lemma gl_mulVec_inv {d : ℕ} (A : ResGL d) (x : Fin d → ℝ) : A.1 *ᵥ (A⁻¹.1 *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-! ### The gauge of a vertex -/

/-- Theorem 256 for one vertex: two pairs (reader, writer) with the same kernel, the same image and the same
composition differ by a gauge. -/
lemma gauge_exists {d e f : ℕ} (R R' : Matrix (Fin f) (Fin d) ℝ) (W W' : Matrix (Fin e) (Fin f) ℝ)
    (hker : ∀ x, R *ᵥ x = 0 ↔ R' *ᵥ x = 0)
    (him : LinearMap.range W.mulVecLin = LinearMap.range W'.mulVecLin)
    (hc : W * R = W' * R') : ∃ C : ResGL f, R' = C.1 * R ∧ W' = W * C⁻¹.1 := by
  let F : ℕ → Submodule ℝ (Fin f → ℝ) := fun i => if i = 0 then ⊥ else ⊤
  have F0 : F 0 = ⊥ := by simp [F]
  have F1 : F 1 = ⊤ := by simp [F]
  have hmono : ∀ i < 1, F i ≤ F (i + 1) := by
    intro i _
    simp [F]
  have h := (markedFlag_equivalent_iff (U := Fin d → ℝ) (Y := Fin e → ℝ) 1 F hmono F0 F1
    (R.mulVecLin, W.mulVecLin) (R'.mulVecLin, W'.mulVecLin)).2 (by
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · rw [F0]
          refine ⟨?_, by rw [Submodule.map_bot, Submodule.map_bot]⟩
          ext x
          simp only [Submodule.mem_comap, Submodule.mem_bot, Matrix.mulVecLin_apply]
          exact hker x
        · rw [F1]
          refine ⟨by rw [Submodule.comap_top, Submodule.comap_top], ?_⟩
          rw [Submodule.map_top, Submodule.map_top]
          exact him
      · show W.mulVecLin.comp R.mulVecLin = W'.mulVecLin.comp R'.mulVecLin
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hc])
  obtain ⟨C, -, h1, h2⟩ := h
  have e1 : C.toLinearMap ∘ₗ C.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => C.apply_symm_apply x
  have e2 : C.symm.toLinearMap ∘ₗ C.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => C.symm_apply_apply x
  let c : ResGL f := ⟨LinearMap.toMatrix' C.toLinearMap, LinearMap.toMatrix' C.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, e1, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, e2, LinearMap.toMatrix'_id]⟩
  refine ⟨c, ?_, ?_⟩
  · apply mulVec_ext_rect
    intro x
    have h3 : R' *ᵥ x = C.toLinearMap (R *ᵥ x) := LinearMap.congr_fun h1 x
    rw [← Matrix.mulVec_mulVec, h3]
    exact (toMatrix'_mulVec' C.toLinearMap (R *ᵥ x)).symm
  · apply mulVec_ext_rect
    intro x
    have h3 : W' *ᵥ x = W *ᵥ (C.symm x) := LinearMap.congr_fun h2 x
    rw [← Matrix.mulVec_mulVec, h3]
    exact congrArg (fun v => W *ᵥ v) (toMatrix'_mulVec' C.symm.toLinearMap x).symm

/-- The image of the transpose is determined by the kernel. -/
lemma range_transpose_le {d f : ℕ} (M N : Matrix (Fin f) (Fin d) ℝ)
    (h : ∀ x, N *ᵥ x = 0 → M *ᵥ x = 0) :
    LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.range Nᵀ.mulVecLin := by
  have hk : LinearMap.ker N.mulVecLin ≤ LinearMap.ker M.mulVecLin :=
    fun x hx => LinearMap.mem_ker.2 (h x (LinearMap.mem_ker.1 hx))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker N.mulVecLin).liftQ N.mulVecLin le_rfl)
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hM : M = LinearMap.toMatrix' (((LinearMap.ker N.mulVecLin).liftQ M.mulVecLin hk).comp g) * N := by
    apply mulVec_ext_rect
    intro x
    have h1 : g (N *ᵥ x) = Submodule.Quotient.mk x :=
      LinearMap.congr_fun hg (Submodule.Quotient.mk x)
    rw [← Matrix.mulVec_mulVec, toMatrix'_mulVec', LinearMap.comp_apply, h1]
    rfl
  rintro _ ⟨y, rfl⟩
  refine ⟨(LinearMap.toMatrix'
    (((LinearMap.ker N.mulVecLin).liftQ M.mulVecLin hk).comp g))ᵀ *ᵥ y, ?_⟩
  show Nᵀ *ᵥ (_ *ᵥ y) = Mᵀ *ᵥ y
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hM]

/-- The contragredient map `C^{-⊤}`. -/
def contra {f : ℕ} (C : ResGL f) : ResGL f :=
  ⟨(C⁻¹.1)ᵀ, C.1ᵀ, by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

/-! ### The scalar product and the projectors under a map that preserves the scalar product -/

section Gamma
variable {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {A : ResGL d}

lemma gamma_mul (h : A.1ᵀ * Γ * A.1 = Γ) : Γ * A.1 = (A⁻¹.1)ᵀ * Γ := by
  calc Γ * A.1 = (A.1 * A⁻¹.1)ᵀ * (Γ * A.1) := by
        rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul]
    _ = (A⁻¹.1)ᵀ * (A.1ᵀ * Γ * A.1) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (A⁻¹.1)ᵀ * Γ := by rw [h]

lemma gamma_inv (hΓ : Γ.PosDef) (h : A.1ᵀ * Γ * A.1 = Γ) : A.1 * Γ⁻¹ = Γ⁻¹ * (A⁻¹.1)ᵀ := by
  have hu : IsUnit Γ.det := hΓ.det_pos.ne'.isUnit
  calc A.1 * Γ⁻¹ = Γ⁻¹ * (Γ * A.1) * Γ⁻¹ := by
        rw [← Matrix.mul_assoc Γ⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = Γ⁻¹ * ((A⁻¹.1)ᵀ * Γ) * Γ⁻¹ := by rw [gamma_mul h]
    _ = Γ⁻¹ * (A⁻¹.1)ᵀ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

lemma gammaProj_mem {U : Submodule ℝ (Fin d → ℝ)} {P : Matrix (Fin d) (Fin d) ℝ}
    (h : IsGammaProjector Γ U P) (x : Fin d → ℝ) : x ∈ U ↔ P *ᵥ x = x :=
  ⟨h.2.1 x, fun e => by
    have h1 := h.1 x
    rwa [e] at h1⟩

lemma gammaProj_conj (hA : A.1ᵀ * Γ * A.1 = Γ) {U U' : Submodule ℝ (Fin d → ℝ)}
    {P : Matrix (Fin d) (Fin d) ℝ} (h : IsGammaProjector Γ U P)
    (hU : ∀ x, x ∈ U' ↔ A⁻¹.1 *ᵥ x ∈ U) : IsGammaProjector Γ U' (A.1 * P * A⁻¹.1) := by
  refine ⟨fun x => ?_, fun u hu => ?_, fun x u hu => ?_⟩
  · rw [hU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl_inv_mulVec]
    exact h.1 _
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.2.1 _ ((hU u).1 hu), gl_mulVec_inv]
  · have e : x - (A.1 * P * A⁻¹.1) *ᵥ x = A.1 *ᵥ (A⁻¹.1 *ᵥ x - P *ᵥ (A⁻¹.1 *ᵥ x)) := by
      rw [Matrix.mulVec_sub, gl_mulVec_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have e2 : ∀ a b, (A.1 *ᵥ a) ⬝ᵥ (Γ *ᵥ (A.1 *ᵥ b)) = a ⬝ᵥ (Γ *ᵥ b) := by
      intro a b
      rw [mulVec_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA]
    have h1 := h.2.2 (A⁻¹.1 *ᵥ x) _ ((hU u).1 hu)
    rw [← e2, gl_mulVec_inv] at h1
    rw [e]
    exact h1

lemma mem_of_gammaProj_conj {U U' : Submodule ℝ (Fin d → ℝ)} {P P' : Matrix (Fin d) (Fin d) ℝ}
    (h : IsGammaProjector Γ U P) (h' : IsGammaProjector Γ U' P') (hP : P' = A.1 * P * A⁻¹.1)
    (x : Fin d → ℝ) : x ∈ U' ↔ A⁻¹.1 *ᵥ x ∈ U := by
  rw [gammaProj_mem h', gammaProj_mem h, hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro e
    have h1 := congrArg (fun v => A⁻¹.1 *ᵥ v) e
    simp only [gl_inv_mulVec] at h1
    exact h1
  · intro e
    rw [e, gl_mulVec_inv]

lemma ker_conj {f : ℕ} (C : ResGL f) (M : Matrix (Fin f) (Fin d) ℝ) (A : ResGL d) (x : Fin d → ℝ) :
    x ∈ LinearMap.ker (C.1 * M * A⁻¹.1).mulVecLin ↔ A⁻¹.1 *ᵥ x ∈ LinearMap.ker M.mulVecLin := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact ⟨fun h => unit_mulVec_eq_zero C h, fun h => by rw [h, Matrix.mulVec_zero]⟩

lemma range_conj {f : ℕ} (C : ResGL f) (M : Matrix (Fin d) (Fin f) ℝ) (A : ResGL d) (x : Fin d → ℝ) :
    x ∈ LinearMap.range (A.1 * M * C⁻¹.1).mulVecLin ↔
      A⁻¹.1 *ᵥ x ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨C⁻¹.1 *ᵥ y, ?_⟩
    show M *ᵥ (C⁻¹.1 *ᵥ y) = A⁻¹.1 *ᵥ ((A.1 * M * C⁻¹.1) *ᵥ y)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl_inv_mulVec]
  · rintro ⟨y, hy⟩
    refine ⟨C.1 *ᵥ y, ?_⟩
    have hy' : M *ᵥ y = A⁻¹.1 *ᵥ x := hy
    show (A.1 * M * C⁻¹.1) *ᵥ (C.1 *ᵥ y) = x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gl_inv_mulVec, hy', gl_mulVec_inv]

lemma mul_vecMulVec_mul (B B' : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    B * Matrix.vecMulVec u v * B' = Matrix.vecMulVec (B *ᵥ u) (B'ᵀ *ᵥ v) := by
  ext c c'
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end Gamma

/-! ### The family of a diagram under a recoding -/

variable {S : ResidualScheme}

lemma markMap_eq {ρ : Recoding S} {A : ResGL S.width} (hb : ∀ ℓ, ρ.bndLin ℓ = A)
    (hs : ∀ ℓ, ρ.bndShift ℓ = 0) (hw : ∀ k, ρ.writerOut k = A) (hn : ∀ m, ρ.normOut m = A)
    (a : S.Mark) (v : Fin S.width → ℝ) :
    ρ.markMap a v = if S.markKind a then (A⁻¹.1)ᵀ *ᵥ v else A.1 *ᵥ v := by
  unfold Recoding.markMap Recoding.bnd
  cases S.markSite a <;> cases S.markKind a <;> simp [hb, hs, hw, hn]

/-- A recoding with the residual map `A` conjugates the family `𝓕(G)` by `A` and carries the marked vectors
by `A`. -/
lemma family_of_aligns {Γ : Matrix (Fin S.width) (Fin S.width) ℝ} (hΓ : Γ.PosDef)
    {G G' : ResidualDiagram S} {ρ : Recoding S} (h : ρ.Aligns G G') {A : ResGL S.width}
    (hA : A.1ᵀ * Γ * A.1 = Γ) (hb : ∀ ℓ, ρ.bndLin ℓ = A) (hs : ∀ ℓ, ρ.bndShift ℓ = 0)
    (hw : ∀ k, ρ.writerOut k = A) (hn : ∀ m, ρ.normOut m = A) (D : FamilyData Γ G) :
    ∃ D' : FamilyData Γ (G'.permute ρ.sigma), (∀ i, D'.mat i = A.1 * D.mat i * A⁻¹.1) ∧
      ∀ a, markVector Γ (G'.permute ρ.sigma) a = A.1 *ᵥ markVector Γ G a := by
  unfold Recoding.Aligns at h
  dsimp only at h
  obtain ⟨-, -, -, hR, hW, hP, hQ, hm, -, -⟩ := h
  simp only [hw, hn] at hR hW hP hQ
  generalize G'.permute ρ.sigma = G'' at *
  have hmark : ∀ a, markVector Γ G'' a = A.1 *ᵥ markVector Γ G a := by
    intro a
    unfold markVector
    rw [hm a, markMap_eq hb hs hw hn]
    split_ifs
    · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gamma_inv hΓ hA]
    · rfl
  refine ⟨{
    prKerR := fun k => A.1 * D.prKerR k * A⁻¹.1
    prImW := fun k => A.1 * D.prImW k * A⁻¹.1
    prKerP := fun k => A.1 * D.prKerP k * A⁻¹.1
    prKerQ := fun k => A.1 * D.prKerQ k * A⁻¹.1
    isKerR := fun k => gammaProj_conj hA (D.isKerR k) (fun x => by rw [hR k]; exact ker_conj _ _ _ x)
    isImW := fun k => gammaProj_conj hA (D.isImW k) (fun x => by rw [hW k]; exact range_conj _ _ _ x)
    isKerP := fun k => gammaProj_conj hA (D.isKerP k) (fun x => by rw [hP k]; exact ker_conj _ _ _ x)
    isKerQ := fun k => gammaProj_conj hA (D.isKerQ k) (fun x => by
      rw [hQ k]; exact ker_conj (contra (ρ.gaugeP k)) _ _ x) }, ?_, hmark⟩
  rintro (k | k | k | k | k | k | ⟨a, b⟩)
  · show G''.writer k * G''.reader k = A.1 * (G.writer k * G.reader k) * A⁻¹.1
    rw [hW k, hR k]
    calc A.1 * G.writer k * (ρ.gaugeT k)⁻¹.1 * ((ρ.gaugeT k).1 * G.reader k * A⁻¹.1)
        = A.1 * G.writer k * ((ρ.gaugeT k)⁻¹.1 * (ρ.gaugeT k).1) * G.reader k * A⁻¹.1 := by
          simp only [Matrix.mul_assoc]
      _ = A.1 * (G.writer k * G.reader k) * A⁻¹.1 := by
          rw [Units.inv_mul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  · rfl
  · rfl
  · show Γ⁻¹ * (G''.readP k)ᵀ * G''.readQ k = A.1 * (Γ⁻¹ * (G.readP k)ᵀ * G.readQ k) * A⁻¹.1
    rw [hP k, hQ k]
    calc Γ⁻¹ * ((ρ.gaugeP k).1 * G.readP k * A⁻¹.1)ᵀ * (((ρ.gaugeP k)⁻¹.1)ᵀ * G.readQ k * A⁻¹.1)
        = (Γ⁻¹ * (A⁻¹.1)ᵀ) * (G.readP k)ᵀ * ((ρ.gaugeP k).1ᵀ * ((ρ.gaugeP k)⁻¹.1)ᵀ) *
            G.readQ k * A⁻¹.1 := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = A.1 * (Γ⁻¹ * (G.readP k)ᵀ * G.readQ k) * A⁻¹.1 := by
          rw [← gamma_inv hΓ hA, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
            Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  · rfl
  · rfl
  · show Matrix.vecMulVec (markVector Γ G'' a) (Γ *ᵥ markVector Γ G'' b) =
      A.1 * Matrix.vecMulVec (markVector Γ G a) (Γ *ᵥ markVector Γ G b) * A⁻¹.1
    rw [mul_vecMulVec_mul, hmark a, hmark b, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, gamma_mul hA]

/-- Conversely, if a map `A` of the stabilizer conjugates the family `𝓕(G)` into `𝓕(σG')` and carries the
marked vectors, and the scalar tables coincide, the diagrams are aligned. -/
lemma aligned_of_family {Γ : Matrix (Fin S.width) (Fin S.width) ℝ} (hΓ : Γ.PosDef)
    {G G' : ResidualDiagram S} {A : ResGL S.width} (hSt : A ∈ normStabilizer S.width S.nu)
    (hA : A.1ᵀ * Γ * A.1 = Γ) (σ : S.symm) (D : FamilyData Γ G) (D' : FamilyData Γ (G'.permute σ))
    (hmat : ∀ i, D'.mat i = A.1 * D.mat i * A⁻¹.1)
    (hmark : ∀ a, markVector Γ (G'.permute σ) a = A.1 *ᵥ markVector Γ G a)
    (htT : ∀ k, G.tabT k = (G'.permute σ).tabT k) (htP : ∀ k, G.tabP k = (G'.permute σ).tabP k) :
    G.Aligned G' := by
  have hu : IsUnit Γ.det := hΓ.det_pos.ne'.isUnit
  have hT : ∀ k, ∃ C : ResGL (S.dimT k),
      (G'.permute σ).reader k = C.1 * G.reader k * A⁻¹.1 ∧
        (G'.permute σ).writer k = A.1 * G.writer k * C⁻¹.1 := by
    intro k
    obtain ⟨C, h1, h2⟩ := gauge_exists (G.reader k * A⁻¹.1) ((G'.permute σ).reader k)
      (A.1 * G.writer k) ((G'.permute σ).writer k)
      (fun x => by
        have h1 := mem_of_gammaProj_conj (D.isKerR k) (D'.isKerR k) (hmat (Sum.inr (Sum.inl k))) x
        rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h1
        rw [← Matrix.mulVec_mulVec]
        exact h1.symm)
      (by
        ext x
        have h1 := range_conj 1 (G.writer k) A x
        rw [inv_one, Units.val_one, Matrix.mul_one] at h1
        rw [h1]
        exact (mem_of_gammaProj_conj (D.isImW k) (D'.isImW k)
          (hmat (Sum.inr (Sum.inr (Sum.inl k)))) x).symm)
      (by
        have h1 : (G'.permute σ).writer k * (G'.permute σ).reader k =
            A.1 * (G.writer k * G.reader k) * A⁻¹.1 := hmat (Sum.inl k)
        rw [h1]
        simp only [Matrix.mul_assoc])
    exact ⟨C, by rw [h1, Matrix.mul_assoc], h2⟩
  have hPQ : ∀ k, ∃ C : ResGL (S.dimP k),
      (G'.permute σ).readP k = C.1 * G.readP k * A⁻¹.1 ∧
        (G'.permute σ).readQ k = (C⁻¹.1)ᵀ * G.readQ k * A⁻¹.1 := by
    intro k
    have hkP : ∀ x, (G.readP k * A⁻¹.1) *ᵥ x = 0 ↔ (G'.permute σ).readP k *ᵥ x = 0 := by
      intro x
      have h1 := mem_of_gammaProj_conj (D.isKerP k) (D'.isKerP k)
        (hmat (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h1
      rw [← Matrix.mulVec_mulVec]
      exact h1.symm
    obtain ⟨C, h1, h2⟩ := gauge_exists (G.readQ k * A⁻¹.1) ((G'.permute σ).readQ k)
      (G.readP k * A⁻¹.1)ᵀ ((G'.permute σ).readP k)ᵀ
      (fun x => by
        have h1 := mem_of_gammaProj_conj (D.isKerQ k) (D'.isKerQ k)
          (hmat (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))))) x
        rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at h1
        rw [← Matrix.mulVec_mulVec]
        exact h1.symm)
      (le_antisymm (range_transpose_le _ _ fun x hx => (hkP x).2 hx)
        (range_transpose_le _ _ fun x hx => (hkP x).1 hx))
      (by
        have h1 : Γ⁻¹ * ((G'.permute σ).readP k)ᵀ * (G'.permute σ).readQ k =
            A.1 * (Γ⁻¹ * (G.readP k)ᵀ * G.readQ k) * A⁻¹.1 :=
          hmat (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        have h2 : A.1 * (Γ⁻¹ * (G.readP k)ᵀ * G.readQ k) * A⁻¹.1 =
            Γ⁻¹ * ((G.readP k * A⁻¹.1)ᵀ * (G.readQ k * A⁻¹.1)) := by
          calc A.1 * (Γ⁻¹ * (G.readP k)ᵀ * G.readQ k) * A⁻¹.1
              = (A.1 * Γ⁻¹) * (G.readP k)ᵀ * G.readQ k * A⁻¹.1 := by simp only [Matrix.mul_assoc]
            _ = _ := by
              rw [gamma_inv hΓ hA, Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
        have h3 := congrArg (fun M => Γ * M) (h2.symm.trans h1.symm)
        simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul] at h3
        simpa only [← Matrix.mul_assoc] using h3)
    refine ⟨contra C, ?_, ?_⟩
    · have h3 := congrArg Matrix.transpose h2
      rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at h3
      rw [h3, ← Matrix.mul_assoc]
      rfl
    · rw [h1, ← Matrix.mul_assoc]
      show _ = (C.1ᵀ)ᵀ * G.readQ k * A⁻¹.1
      rw [Matrix.transpose_transpose]
  choose cT hcT using hT
  choose cP hcP using hPQ
  let ρ : Recoding S :=
    { bndLin := fun _ => A, bndShift := fun _ => 0, blockOut := fun _ => A, writerOut := fun _ => A,
      normOut := fun _ => A, gaugeT := cT, gaugeP := cP, sigma := σ }
  refine ⟨ρ, ?_⟩
  unfold Recoding.Aligns
  dsimp only
  refine ⟨?_, ?_, ?_, fun k => (hcT k).1, fun k => (hcT k).2, fun k => (hcP k).1, fun k => (hcP k).2,
    ?_, fun k => (htT k).symm, fun k => (htP k).symm⟩
  · intro ℓ x u
    simp [Recoding.bnd, ρ, Matrix.mulVec_add]
  · intro ℓ w
    simp [ρ]
    exact map_sum (Matrix.mulVecLin A.1) _ _
  · intro m x
    have := hSt x
    simpa [Recoding.bnd, ρ] using this
  · intro a
    rw [markMap_eq (A := A) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    have h1 := hmark a
    show (G'.permute σ).marks a = _
    unfold markVector at h1
    split_ifs at h1 ⊢ with hk
    · rw [Matrix.mulVec_mulVec, gamma_inv hΓ hA, ← Matrix.mulVec_mulVec] at h1
      have h2 := congrArg (fun v => Γ *ᵥ v) h1
      simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec,
        ← Matrix.mul_assoc, Matrix.one_mul] using h2
    · exact h1

/-! ### The two criteria -/

/-- Theorem 302, item 2, compact stabilizer. -/
theorem compact_aligned_iff (hN1 : NormContractN1 S.nu) (hN2 : NormContractN2 S.nu)
    (hnorm : Nonempty S.Norm) (hsep : CompactOrbitSeparation)
    (hK : IsCompact (normStabilizer S.width S.nu : Set (ResGL S.width)))
    (Γ : Matrix (Fin S.width) (Fin S.width) ℝ) (hΓ : Γ.PosDef)
    (hinv : ∀ A ∈ normStabilizer S.width S.nu, A.1ᵀ * Γ * A.1 = Γ)
    (G G' : ResidualDiagram S) (D : FamilyData Γ G) :
    G.Aligned G' ↔ ∃ σ : S.symm,
      ((∀ k, G.tabT k = (G'.permute σ).tabT k) ∧ ∀ k, G.tabP k = (G'.permute σ).tabP k) ∧
      ∃ D' : FamilyData Γ (G'.permute σ), ∀ p : MvPolynomial (PointVar (FamIdx S) S.Mark S.width) ℝ,
        IsInvariantPoly (normStabilizer S.width S.nu) p →
          MvPolynomial.eval (pointCoords D.point) p = MvPolynomial.eval (pointCoords D'.point) p := by
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨A, hA, hb, hs, -, hw, hn⟩ := rigidity_aux hN1 hN2 hnorm G G' ρ h
    obtain ⟨D', h1, h2⟩ := family_of_aligns hΓ h (hinv A hA) hb hs hw hn D
    have htab := h.2.2.2.2.2.2.2.2
    refine ⟨ρ.sigma, ⟨fun k => (htab.1 k).symm, fun k => (htab.2 k).symm⟩, D', fun p hp => ?_⟩
    have e : D'.point = pointAct A D.point := Prod.ext (funext h1) (funext h2)
    rw [e]
    exact (hp A hA _).symm
  · rintro ⟨σ, ⟨htT, htP⟩, D', hpoly⟩
    obtain ⟨A, hA, he⟩ := hsep _ _ hK (FamIdx S) S.Mark D'.point D.point
      (fun p hp => (hpoly p hp).symm)
    exact aligned_of_family hΓ hA (hinv A hA) σ D D'
      (fun i => (congrFun (congrArg Prod.fst he) i).symm)
      (fun a => (congrFun (congrArg Prod.snd he) a).symm) htT htP

/-- Theorem 302, item 2, orthogonal stabilizer. -/
theorem orthogonal_aligned_iff (hN1 : NormContractN1 S.nu) (hN2 : NormContractN2 S.nu)
    (hnorm : Nonempty S.Norm) (hJing : OrthogonalSimilarityCriterion) (hShitov : ShitovWordLength)
    (hSprung₁ : SprungWordLengthFirst) (hSprung₂ : SprungWordLengthSecond)
    (hO : ∀ A : ResGL S.width, A ∈ normStabilizer S.width S.nu ↔ A.1 ∈ orthogonalMatrices S.width)
    (G G' : ResidualDiagram S) (D : FamilyData (1 : Matrix (Fin S.width) (Fin S.width) ℝ) G) :
    G.Aligned G' ↔ ∃ σ : S.symm,
      ((∀ k, G.tabT k = (G'.permute σ).tabT k) ∧ ∀ k, G.tabP k = (G'.permute σ).tabP k) ∧
      ∃ D' : FamilyData (1 : Matrix (Fin S.width) (Fin S.width) ℝ) (G'.permute σ),
        WordTracesAgree D.mat D'.mat (wordLengthBound S.width) := by
  have h1pos : (1 : Matrix (Fin S.width) (Fin S.width) ℝ).PosDef := Matrix.PosDef.one
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨A, hA, hb, hs, -, hw, hn⟩ := rigidity_aux hN1 hN2 hnorm G G' ρ h
    have hAo : A.1ᵀ * A.1 = 1 := (hO A).1 hA
    have hAi : A⁻¹.1 = A.1ᵀ := by
      calc A⁻¹.1 = (A.1ᵀ * A.1) * A⁻¹.1 := by rw [hAo, Matrix.one_mul]
        _ = A.1ᵀ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    obtain ⟨D', h1, -⟩ := family_of_aligns h1pos h (by rw [Matrix.mul_one]; exact hAo) hb hs hw hn D
    have htab := h.2.2.2.2.2.2.2.2
    refine ⟨ρ.sigma, ⟨fun k => (htab.1 k).symm, fun k => (htab.2 k).symm⟩, D', ?_⟩
    exact wordTraces_of_conj D.mat D'.mat A.1 hAo (fun i => by rw [h1 i, hAi]) _
  · rintro ⟨σ, ⟨htT, htP⟩, D', hw⟩
    obtain ⟨Q, hQ, hQA⟩ := hJing S.width (FamIdx S) D.mat D'.mat
      (traces_agree_all hShitov hSprung₁ hSprung₂ _ _ hw)
    have hQ' : Qᵀ * Q = 1 := hQ
    have hsup : ∀ a b, Matrix.vecMulVec (Q *ᵥ markVector 1 G a) (Q *ᵥ markVector 1 G b) =
        Matrix.vecMulVec (markVector 1 (G'.permute σ) a) (markVector 1 (G'.permute σ) b) := by
      intro a b
      have h1 : Q * Matrix.vecMulVec (markVector 1 G a)
            ((1 : Matrix (Fin S.width) (Fin S.width) ℝ) *ᵥ markVector 1 G b) * Qᵀ =
          Matrix.vecMulVec (markVector 1 (G'.permute σ) a)
            ((1 : Matrix (Fin S.width) (Fin S.width) ℝ) *ᵥ markVector 1 (G'.permute σ) b) :=
        hQA (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b)))))))
      rwa [Matrix.one_mulVec, Matrix.one_mulVec, conj_vecMulVec] at h1
    let e := Fintype.equivFin S.Mark
    obtain ⟨s, hs, hsE⟩ := sign_fix (fun y => Q *ᵥ markVector 1 G (e.symm y))
      (fun y => markVector 1 (G'.permute σ) (e.symm y)) (fun y z => hsup _ _)
    have hS : s * s = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hCo : (s • Q)ᵀ * (s • Q) = 1 := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ', hS, one_smul]
    let A : ResGL S.width := ⟨s • Q, (s • Q)ᵀ, Matrix.mul_eq_one_comm.1 hCo, hCo⟩
    refine aligned_of_family h1pos (A := A) ((hO A).2 hCo) (by rw [Matrix.mul_one]; exact hCo) σ D D'
      (fun i => ?_) (fun a => ?_) htT htP
    · show D'.mat i = (s • Q) * D.mat i * (s • Q)ᵀ
      rw [← hQA i]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, smul_smul, hS, one_smul]
    · have h1 := hsE (e a)
      simp only [Equiv.symm_apply_apply] at h1
      show _ = (s • Q) *ᵥ markVector 1 G a
      rw [Matrix.smul_mulVec_assoc]
      exact h1.symm

end

end LTIntRelease.LTInt.Ch3
