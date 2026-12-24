/- Helper lemmas of Section 5.7 (Theorem 519): Gram matrices, smoothness of the metric of the reading, the
surjectivity of its differential and the count of the dimensions. -/
import LTIntRelease.Chapter05.Section07.Definitions
import LTIntRelease.Support.Pseudoinverse

namespace LTIntRelease.LTInt.Ch5
open Finset Support
noncomputable section

/-! ### Gram matrices and the pseudoinverse -/

theorem gram_posDef {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℝ)
    (hB : Function.Injective B.mulVec) : (B.transpose * B).PosDef := by
  classical
  have h1 : (1 : Matrix m m ℝ).PosDef := Matrix.PosDef.one
  have h := h1.conjTranspose_mul_mul_same hB
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem gram_det_ne {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℝ)
    (hB : Function.Injective B.mulVec) : (B.transpose * B).det ≠ 0 :=
  (gram_posDef B hB).det_pos.ne'

/-- For an injective `W`, the pseudoinverse of `W W^T` is `W (W^T W)^{-2} W^T`. -/
theorem pinv_gram {κ : Type*} [Fintype κ] {d : ℕ} (W : Matrix κ (Fin d) ℝ)
    (hW : Function.Injective W.mulVec) :
    pinv (W * W.transpose) = W * (W.transpose * W)⁻¹ * (W.transpose * W)⁻¹ * W.transpose := by
  obtain ⟨Q, hQ⟩ : ∃ Q, W.transpose * W = Q := ⟨_, rfl⟩
  have hdet : IsUnit Q.det := by
    rw [← hQ]; exact isUnit_iff_ne_zero.2 (gram_det_ne W hW)
  have hQs : Q.transpose = Q := by rw [← hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hX1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hX2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have hXs : (Q⁻¹).transpose = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQs]
  rw [hQ]
  generalize Q⁻¹ = X at hX1 hX2 hXs ⊢
  have hQXX : Q * X * X = X := by rw [hX1, Matrix.one_mul]
  have hXXQ : X * X * Q = X := by rw [Matrix.mul_assoc, hX2, Matrix.mul_one]
  have hQXXQ : Q * X * X * Q = 1 := by rw [hQXX, hX2]
  refine pseudoinverse_unique (pinv_spec _) ⟨?_, ?_, ?_, ?_⟩
  · calc W * W.transpose * (W * X * X * W.transpose) * (W * W.transpose)
        = W * (W.transpose * W) * X * X * (W.transpose * W) * W.transpose := by
          simp only [Matrix.mul_assoc]
      _ = W * (Q * X * X * Q) * W.transpose := by rw [hQ]; simp only [Matrix.mul_assoc]
      _ = W * W.transpose := by rw [hQXXQ, Matrix.mul_one]
  · calc W * X * X * W.transpose * (W * W.transpose) * (W * X * X * W.transpose)
        = W * (X * X * (W.transpose * W) * (W.transpose * W) * X * X) * W.transpose := by
          simp only [Matrix.mul_assoc]
      _ = W * (X * X * Q * Q * X * X) * W.transpose := by rw [hQ]
      _ = W * (X * X) * W.transpose := by rw [hXXQ, hX2, Matrix.one_mul]
      _ = W * X * X * W.transpose := by simp only [Matrix.mul_assoc]
  · have e : W * W.transpose * (W * X * X * W.transpose) = W * X * W.transpose := by
      calc W * W.transpose * (W * X * X * W.transpose)
          = W * (W.transpose * W) * X * X * W.transpose := by simp only [Matrix.mul_assoc]
        _ = W * (Q * X * X) * W.transpose := by rw [hQ]; simp only [Matrix.mul_assoc]
        _ = W * X * W.transpose := by rw [hQXX]
    rw [e]
    simp [Matrix.transpose_mul, hXs, Matrix.mul_assoc]
  · have e : W * X * X * W.transpose * (W * W.transpose) = W * X * W.transpose := by
      calc W * X * X * W.transpose * (W * W.transpose)
          = W * (X * X * (W.transpose * W)) * W.transpose := by simp only [Matrix.mul_assoc]
        _ = W * (X * X * Q) * W.transpose := by rw [hQ]
        _ = W * X * W.transpose := by rw [hXXQ]
    rw [e]
    simp [Matrix.transpose_mul, hXs, Matrix.mul_assoc]

/-! ### Smoothness of the entries -/

section Smooth
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : Type*} [Fintype n]
  [DecidableEq n]

theorem contDiff_det {j : ℕ} (M : X → Matrix n n ℝ) (hM : ∀ i k, ContDiff ℝ j fun x => M x i k) :
    ContDiff ℝ j fun x => (M x).det := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM _ _)

theorem contDiff_adjugate {j : ℕ} (M : X → Matrix n n ℝ) (hM : ∀ i k, ContDiff ℝ j fun x => M x i k)
    (i k : n) : ContDiff ℝ j fun x => (M x).adjugate i k := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiff_det _ fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact hM a b

theorem contDiffOn_inv_entries {j : ℕ} (M : X → Matrix n n ℝ)
    (hM : ∀ i k, ContDiff ℝ j fun x => M x i k) {s : Set X} (hs : ∀ x ∈ s, (M x).det ≠ 0)
    (i k : n) : ContDiffOn ℝ j (fun x => (M x)⁻¹ i k) s := by
  have : ∀ x ∈ s, (M x)⁻¹ i k = ((M x).det)⁻¹ * (M x).adjugate i k := fun x hx => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine ContDiffOn.congr ?_ this
  exact ((contDiff_det M hM).contDiffOn.inv hs).mul (contDiff_adjugate M hM i k).contDiffOn

end Smooth

/-! ### Linear algebra of the count of the constraints -/

theorem count_linear {S TNA TNB : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [AddCommGroup TNA] [Module ℝ TNA] [AddCommGroup TNB] [Module ℝ TNB] [FiniteDimensional ℝ TNB]
    (dGA : TNA →ₗ[ℝ] S) (dGB : TNB →ₗ[ℝ] S) (hGB : Function.Surjective dGB)
    (PAt : Submodule ℝ TNA) (PBt : Submodule ℝ TNB) (Mt : Submodule ℝ (TNA × TNB))
    [FiniteDimensional ℝ PAt] [FiniteDimensional ℝ PBt] [FiniteDimensional ℝ Mt]
    (hM : Mt ≤ PAt.prod PBt) (hMA : ∀ u ∈ PAt, ∃ v, (u, v) ∈ Mt)
    (hMB : ∀ v ∈ PBt, ∃ u, (u, v) ∈ Mt) (hG : ∀ uv ∈ Mt, dGA uv.1 = dGB uv.2) (k : ℕ)
    (hk : Module.finrank ℝ (Mt.map (dGA ∘ₗ LinearMap.fst ℝ TNA TNB)) = k) :
    k + Module.finrank ℝ Mt ≤ Module.finrank ℝ PAt + Module.finrank ℝ PBt ∧
      Module.finrank ℝ S + Module.finrank ℝ PBt ≤ k + Module.finrank ℝ TNB := by
  set I := Mt.map (dGA ∘ₗ LinearMap.fst ℝ TNA TNB) with hI
  have hIA : ∀ u ∈ PAt, dGA u ∈ I := fun u hu => by
    obtain ⟨v, hv⟩ := hMA u hu
    exact ⟨(u, v), hv, rfl⟩
  have hIB : ∀ v ∈ PBt, dGB v ∈ I := fun v hv => by
    obtain ⟨u, hu⟩ := hMB v hv
    exact ⟨(u, v), hu, (hG _ hu)⟩
  -- the difference of the two differentials on the product of the tangent spaces
  let Δ : (↥PAt × ↥PBt) →ₗ[ℝ] S :=
    dGA ∘ₗ PAt.subtype ∘ₗ LinearMap.fst ℝ _ _ - dGB ∘ₗ PBt.subtype ∘ₗ LinearMap.snd ℝ _ _
  have hrange : LinearMap.range Δ = I := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      exact I.sub_mem (hIA u u.2) (hIB v v.2)
    · rintro _ ⟨⟨u, v⟩, hm, rfl⟩
      exact ⟨(⟨u, (hM hm).1⟩, 0), by simp [Δ]⟩
  have h1 : Module.finrank ℝ (LinearMap.range Δ) = k := by rw [hrange]; exact hk
  have h2 := LinearMap.finrank_range_add_finrank_ker Δ
  rw [Module.finrank_prod] at h2
  -- the branch lies in the kernel
  let f : Mt →ₗ[ℝ] ↥PAt × ↥PBt :=
    LinearMap.prod
      (LinearMap.codRestrict PAt (LinearMap.fst ℝ TNA TNB ∘ₗ Mt.subtype) fun m => (hM m.2).1)
      (LinearMap.codRestrict PBt (LinearMap.snd ℝ TNA TNB ∘ₗ Mt.subtype) fun m => (hM m.2).2)
  have hf : ∀ m, f m ∈ LinearMap.ker Δ := fun m => by
    rw [LinearMap.mem_ker]
    simp only [Δ, f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.prod_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Submodule.subtype_apply,
      LinearMap.codRestrict_apply, Pi.prod, Submodule.coe_subtype]
    exact sub_eq_zero.2 (hG _ m.2)
  have hfinj : Function.Injective (f.codRestrict (LinearMap.ker Δ) hf) := by
    intro m m' h
    have := congrArg Subtype.val h
    simp only [LinearMap.codRestrict_apply, f, LinearMap.prod_apply, Pi.prod] at this
    obtain ⟨h1, h2⟩ := Prod.mk.inj this
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
  have h3 := LinearMap.finrank_le_finrank_of_injective hfinj
  refine ⟨by omega, ?_⟩
  -- the second inequality
  let g : ↥PBt →ₗ[ℝ] S := dGB ∘ₗ PBt.subtype
  have hgrange : LinearMap.range g = I := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hIB v v.2
    · rintro _ ⟨⟨u, v⟩, hm, rfl⟩
      exact ⟨⟨v, (hM hm).2⟩, (hG _ hm).symm⟩
  have h4 : Module.finrank ℝ (LinearMap.range g) = k := by rw [hgrange]; exact hk
  have h5 := LinearMap.finrank_range_add_finrank_ker g
  let ι : LinearMap.ker g →ₗ[ℝ] LinearMap.ker dGB :=
    (PBt.subtype ∘ₗ (LinearMap.ker g).subtype).codRestrict (LinearMap.ker dGB) fun x => x.2
  have hι : Function.Injective ι := fun x y h => by
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  have h6 := LinearMap.finrank_le_finrank_of_injective hι
  have h7 := LinearMap.finrank_range_add_finrank_ker dGB
  rw [LinearMap.range_eq_top.2 hGB, finrank_top] at h7
  omega

/-- The dimension of the space of coordinates of the symmetric matrices of order `r`. -/
theorem finrank_sym2 (r : ℕ) :
    Module.finrank ℝ (Sym2 (Fin r) → ℝ) = r * (r + 1) / 2 := by
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  simp [mul_comm]

/-! ### Smooth matrix-valued maps -/

section Entries
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m n l : Type*}

/-- The entries of a matrix-valued map are `C^j` on `s`. -/
def EntriesSmooth (j : ℕ) (s : Set X) (M : X → Matrix m n ℝ) : Prop :=
  ∀ i k, ContDiffOn ℝ j (fun x => M x i k) s

theorem EntriesSmooth.mul [Fintype n] {j : ℕ} {s : Set X} {A : X → Matrix m n ℝ}
    {B : X → Matrix n l ℝ} (hA : EntriesSmooth j s A) (hB : EntriesSmooth j s B) :
    EntriesSmooth j s (fun x => A x * B x) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun a _ => (hA i a).mul (hB a k)

theorem EntriesSmooth.transpose {j : ℕ} {s : Set X} {A : X → Matrix m n ℝ}
    (hA : EntriesSmooth j s A) : EntriesSmooth j s (fun x => (A x).transpose) :=
  fun i k => hA k i

theorem EntriesSmooth.const {j : ℕ} {s : Set X} (C : Matrix m n ℝ) :
    EntriesSmooth j s (fun _ => C) := fun _ _ => contDiffOn_const

theorem EntriesSmooth.of_contDiff {j : ℕ} {s : Set X} {M : X → Matrix m n ℝ}
    (h : ∀ i k, ContDiff ℝ j fun x => M x i k) : EntriesSmooth j s M :=
  fun i k => (h i k).contDiffOn

end Entries

/-! ### The reading matrix and the metric of the reading -/

section Reading
variable {d r : ℕ} {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]

theorem readMatrix_entry (P : Matrix κ V ℝ) (b : ReadBlock d V) (i : κ) (k : Fin d) :
    readMatrix P b i k = (∑ v, P i v * b.2 v k) * b.1 k := by
  show (P * Matrix.of b.2 * Matrix.diagonal b.1) i k = _
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  rfl

theorem contDiff_readMatrix (P : Matrix κ V ℝ) (j : ℕ) (i : κ) (k : Fin d) :
    ContDiff ℝ j fun b : ReadBlock d V => readMatrix P b i k := by
  simp_rw [readMatrix_entry]
  have hs : ∀ v, ContDiff ℝ j fun b : ReadBlock d V => b.2 v k := fun v =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_snd v) k
  have hf : ContDiff ℝ j fun b : ReadBlock d V => b.1 k := contDiff_pi.1 contDiff_fst k
  exact (ContDiff.sum fun v _ => contDiff_const.mul (hs v)).mul hf

/-- The set of the blocks at which the reading matrix has a Gram matrix of nonzero determinant. -/
def gramOpen (P : Matrix κ V ℝ) : Set (ReadBlock d V) :=
  {b | ((readMatrix P b).transpose * readMatrix P b).det ≠ 0}

theorem gram_entries_smooth (P : Matrix κ V ℝ) (j : ℕ) (i k : Fin d) :
    ContDiff ℝ j fun b : ReadBlock d V => ((readMatrix P b).transpose * readMatrix P b) i k := by
  have h : EntriesSmooth j (Set.univ : Set (ReadBlock d V))
      (fun b => (readMatrix P b).transpose * readMatrix P b) :=
    (EntriesSmooth.of_contDiff (contDiff_readMatrix P j)).transpose.mul
      (EntriesSmooth.of_contDiff (contDiff_readMatrix P j))
  exact contDiffOn_univ.1 (h i k)

theorem isOpen_gramOpen (P : Matrix κ V ℝ) : IsOpen (gramOpen (d := d) P) :=
  isOpen_ne_fun (contDiff_det _ (gram_entries_smooth P 0)).continuous continuous_const

theorem inj_of_det_ne {W : Matrix κ (Fin d) ℝ} (h : (W.transpose * W).det ≠ 0) :
    Function.Injective W.mulVec := by
  have hu : IsUnit (W.transpose * W) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have hinj : Function.Injective (W.transpose * W).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hu
  intro x y hxy
  apply hinj
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- The metric of the reading as the Gram matrix of `(W^T W)^{-1} W^T T`. -/
theorem metricB_closed {T : Matrix κ (Fin r) ℝ} {W : Matrix κ (Fin d) ℝ}
    (hW : Function.Injective W.mulVec) :
    metricB T W = ((W.transpose * W)⁻¹ * W.transpose * T).transpose *
      ((W.transpose * W)⁻¹ * W.transpose * T) := by
  unfold metricB
  rw [pinv_gram W hW]
  have hs : ((W.transpose * W)⁻¹).transpose = (W.transpose * W)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.transpose_mul, hs, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- For an exact prediction the least-squares solution is the matrix `J`. -/
theorem ls_exact {W : Matrix κ (Fin d) ℝ} {J : Matrix (Fin d) (Fin r) ℝ}
    (hW : Function.Injective W.mulVec) :
    (W.transpose * W)⁻¹ * W.transpose * (W * J) = J := by
  have hu : IsUnit (W.transpose * W).det := isUnit_iff_ne_zero.2 (gram_det_ne W hW)
  calc (W.transpose * W)⁻¹ * W.transpose * (W * J)
      = (W.transpose * W)⁻¹ * (W.transpose * W) * J := by simp only [Matrix.mul_assoc]
    _ = J := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Theorem 519, item 1, algebra: for an exact prediction the two metrics coincide. -/
theorem metricB_exact {W : Matrix κ (Fin d) ℝ} {J : Matrix (Fin d) (Fin r) ℝ}
    (hW : Function.Injective W.mulVec) : metricB (W * J) W = metricA J := by
  rw [metricB_closed hW, ls_exact hW]
  rfl

/-- The least-squares solution `Y_b = (W_b^T W_b)^{-1} W_b^T T`. -/
def lsSolution (P : Matrix κ V ℝ) (T : Matrix κ (Fin r) ℝ) (b : ReadBlock d V) :
    Matrix (Fin d) (Fin r) ℝ :=
  ((readMatrix P b).transpose * readMatrix P b)⁻¹ * (readMatrix P b).transpose * T

theorem lsSolution_smooth (P : Matrix κ V ℝ) (T : Matrix κ (Fin r) ℝ) (j : ℕ) :
    EntriesSmooth j (gramOpen (d := d) P) (lsSolution P T) := by
  have hX : EntriesSmooth j (gramOpen (d := d) P)
      (fun b => ((readMatrix P b).transpose * readMatrix P b)⁻¹) :=
    fun i k => contDiffOn_inv_entries _ (gram_entries_smooth P j) (fun b hb => hb) i k
  have hW : EntriesSmooth j (gramOpen (d := d) P) (fun b => readMatrix P b) :=
    EntriesSmooth.of_contDiff (contDiff_readMatrix P j)
  exact (hX.mul hW.transpose).mul (EntriesSmooth.const T)

theorem symCoords_metricB (P : Matrix κ V ℝ) (T : Matrix κ (Fin r) ℝ) {b : ReadBlock d V}
    (hb : b ∈ gramOpen P) (i k : Fin r) :
    symCoords (metricB T (readMatrix P b)) s(i, k) =
      ((lsSolution P T b).transpose * lsSolution P T b) i k / 2 +
        ((lsSolution P T b).transpose * lsSolution P T b) k i / 2 := by
  rw [metricB_closed (inj_of_det_ne hb)]
  simp only [symCoords, Sym2.lift_mk, lsSolution]
  ring

/-- Theorem 519: the metric of the reading is `C^j` near a point where the reading matrix is
injective. -/
theorem contDiffOn_metricB (P : Matrix κ V ℝ) (T : Matrix κ (Fin r) ℝ) (j : ℕ) :
    ContDiffOn ℝ j (fun b : ReadBlock d V => symCoords (metricB T (readMatrix P b)))
      (gramOpen P) := by
  have hY := lsSolution_smooth (d := d) P T j
  have hG : EntriesSmooth j (gramOpen (d := d) P)
      (fun b => (lsSolution P T b).transpose * lsSolution P T b) := hY.transpose.mul hY
  rw [contDiffOn_pi]
  intro σ
  induction σ using Sym2.ind with
  | h i k =>
    exact ContDiffOn.congr (((hG i k).div_const 2).add ((hG k i).div_const 2))
      fun b hb => symCoords_metricB P T hb i k

end Reading

/-! ### Derivatives of matrix-valued maps of one variable -/

section MatDeriv
variable {m n l : Type*}

/-- The matrix `M'` is the derivative of the matrix-valued map `M` at `t`, entry by entry. -/
def MatDeriv (M : ℝ → Matrix m n ℝ) (M' : Matrix m n ℝ) (t : ℝ) : Prop :=
  ∀ i k, HasDerivAt (fun s => M s i k) (M' i k) t

theorem MatDeriv.mul [Fintype n] {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n l ℝ}
    {A' : Matrix m n ℝ} {B' : Matrix n l ℝ} {t : ℝ} (hA : MatDeriv A A' t) (hB : MatDeriv B B' t) :
    MatDeriv (fun s => A s * B s) (A' * B t + A t * B') t := by
  intro i k
  have h := HasDerivAt.sum (u := Finset.univ) fun a _ => (hA i a).mul (hB a k)
  simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

theorem MatDeriv.transpose {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {t : ℝ}
    (h : MatDeriv A A' t) : MatDeriv (fun s => (A s).transpose) A'.transpose t :=
  fun i k => h k i

theorem MatDeriv.const (C : Matrix m n ℝ) (t : ℝ) : MatDeriv (fun _ => C) 0 t := fun i k => by
  simpa using hasDerivAt_const t (C i k)

theorem MatDeriv.affine (C H : Matrix m n ℝ) (t : ℝ) : MatDeriv (fun s => C + s • H) H t :=
  fun i k => by
    simpa using ((hasDerivAt_id t).mul_const (H i k)).const_add (C i k)

theorem MatDeriv.congr_eventually {A B : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {t : ℝ}
    (h : ∀ᶠ s in nhds t, B s = A s) (hA : MatDeriv A A' t) : MatDeriv B A' t :=
  fun i k => (hA i k).congr_of_eventuallyEq (h.mono fun s hs => by simp only [hs])

theorem MatDeriv.unique {A : ℝ → Matrix m n ℝ} {A' A'' : Matrix m n ℝ} {t : ℝ}
    (h : MatDeriv A A' t) (h' : MatDeriv A A'' t) : A' = A'' := by
  ext i k
  exact (h i k).unique (h' i k)

end MatDeriv

/-! ### Theorem 519: the differential of the metric of the reading is surjective -/

section Surjective
variable {d r : ℕ} {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]

theorem fderiv_metricB_surjective {j : ℕ} (hj : 1 ≤ j) (P : Matrix κ V ℝ)
    (T : Matrix κ (Fin r) ℝ) (b₀ : ReadBlock d V) (J₀ : Matrix (Fin d) (Fin r) ℝ)
    (hW₀ : Function.Injective (readMatrix P b₀).mulVec) (hTJ : T = readMatrix P b₀ * J₀)
    (hT : Function.Injective T.mulVec) :
    Function.Surjective
      (fderiv ℝ (fun b : ReadBlock d V => symCoords (metricB T (readMatrix P b))) b₀) := by
  intro Sv
  rcases b₀ with ⟨γ, U⟩
  -- the symmetric matrix with the coordinates `Sv`
  obtain ⟨S, hS, hSc⟩ : ∃ S : Matrix (Fin r) (Fin r) ℝ, S.transpose = S ∧ symCoords S = Sv := by
    refine ⟨Matrix.of fun i k => Sv s(i, k), ?_, ?_⟩
    · ext i k
      show Sv s(k, i) = Sv s(i, k)
      rw [Sym2.eq_swap]
    · funext σ
      induction σ using Sym2.ind with
      | h i k =>
        simp only [symCoords, Sym2.lift_mk, Matrix.of_apply]
        rw [Sym2.eq_swap (a := k) (b := i)]
        ring
  have hJ₀ : Function.Injective J₀.mulVec := fun x y h => hT (by
    rw [hTJ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h])
  have hu₀ : IsUnit (J₀.transpose * J₀).det := isUnit_iff_ne_zero.2 (gram_det_ne J₀ hJ₀)
  -- the matrix `K` of the change of the output matrix
  set Lm : Matrix (Fin r) (Fin d) ℝ := (J₀.transpose * J₀)⁻¹ * J₀.transpose with hLm
  have hL : Lm * J₀ = 1 := by
    rw [hLm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu₀]
  set K : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (Lm.transpose * S * Lm) with hK
  have hKt : K.transpose = K := by
    simp [hK, Matrix.transpose_smul, Matrix.transpose_mul, hS, Matrix.mul_assoc]
  have hKsum : K + K.transpose = Lm.transpose * S * Lm := by
    rw [hKt]
    ext i k
    simp [hK]
    ring
  have hKK : J₀.transpose * (K + K.transpose) * J₀ = S := by
    rw [hKsum]
    calc J₀.transpose * (Lm.transpose * S * Lm) * J₀
        = (Lm * J₀).transpose * S * (Lm * J₀) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S := by rw [hL]; simp
  -- the scales are nonzero
  have hγ : ∀ i, γ i ≠ 0 := by
    intro i hi
    have h0 : (readMatrix P (γ, U)).mulVec (Pi.single i 1) = (readMatrix P (γ, U)).mulVec 0 := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, readMatrix_entry, hi]
    have := hW₀ h0
    exact absurd (by simpa using congrFun this i : (1 : ℝ) = 0) one_ne_zero
  set Dg : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal γ with hDg
  set Di : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i => (γ i)⁻¹ with hDi
  have hDiDg : Di * Dg = 1 := by
    rw [hDi, hDg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ (hγ i))
  have hW₀def : readMatrix P (γ, U) = P * Matrix.of U * Dg := rfl
  -- the direction of the change of the output matrix
  set Vm : V → Fin d → ℝ := fun v k => -(Matrix.of U * Dg * K * Di) v k with hVmdef
  have hVm : Matrix.of Vm = -(Matrix.of U * Dg * K * Di) := by
    ext v k
    simp [Vm]
  set H : Matrix κ (Fin d) ℝ := P * Matrix.of Vm * Dg with hH
  have hHW : H = -(readMatrix P (γ, U) * K) := by
    have : H = -(P * Matrix.of U * Dg * K * (Di * Dg)) := by
      rw [hH, hVm]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [this, hDiDg, Matrix.mul_one, hW₀def]
  -- the path
  set ρ : ℝ → ReadBlock d V := fun t => (γ, U + t • Vm) with hρdef
  have hρ0 : ρ 0 = (γ, U) := by simp [ρ]
  have hWρ : ∀ t, readMatrix P (ρ t) = readMatrix P (γ, U) + t • H := by
    intro t
    have e : Matrix.of (U + t • Vm) = Matrix.of U + t • Matrix.of Vm := by
      ext v k
      simp
    show P * Matrix.of (U + t • Vm) * Dg = _
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hb₀ : (γ, U) ∈ gramOpen (d := d) P := gram_det_ne _ hW₀
  have hNnhds : gramOpen (d := d) P ∈ nhds (γ, U) := (isOpen_gramOpen P).mem_nhds hb₀
  have hρcont : Continuous ρ :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have hev : ∀ᶠ t in nhds (0 : ℝ), ρ t ∈ gramOpen (d := d) P :=
    hρcont.continuousAt.preimage_mem_nhds (by rw [hρ0]; exact hNnhds)
  have hρd : HasDerivAt ρ ((0 : Fin d → ℝ), Vm) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => U + t • Vm) Vm 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Vm).const_add U
    exact (hasDerivAt_const (0 : ℝ) γ).prodMk h2
  have hBd : DifferentiableAt ℝ
      (fun b : ReadBlock d V => symCoords (metricB T (readMatrix P b))) (γ, U) :=
    ((contDiffOn_metricB P T j).contDiffAt hNnhds).differentiableAt (by exact_mod_cast hj)
  have hYd : ∀ i l, DifferentiableAt ℝ (fun t => lsSolution P T (ρ t) i l) 0 := by
    intro i l
    have h1 : DifferentiableAt ℝ (fun b : ReadBlock d V => lsSolution P T b i l) (ρ 0) := by
      rw [hρ0]
      exact ((lsSolution_smooth P T j i l).contDiffAt hNnhds).differentiableAt
        (by exact_mod_cast hj)
    exact (h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hρd).differentiableAt
  set Y' : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of fun i l => deriv (fun t => lsSolution P T (ρ t) i l) 0 with hY'
  have hYD : MatDeriv (fun t => lsSolution P T (ρ t)) Y' 0 := fun i l => (hYd i l).hasDerivAt
  set W₀ : Matrix κ (Fin d) ℝ := readMatrix P (γ, U) with hW₀set
  have hWD : MatDeriv (fun t => readMatrix P (ρ t)) H 0 := by
    have : (fun t => readMatrix P (ρ t)) = fun t => W₀ + t • H := funext hWρ
    rw [this]
    exact MatDeriv.affine W₀ H 0
  have hWD0 : readMatrix P (ρ 0) = W₀ := by rw [hρ0]
  have hQD := hWD.transpose.mul hWD
  simp only [hWD0] at hQD
  have hY0 : lsSolution P T (ρ 0) = J₀ := by
    rw [hρ0]
    unfold lsSolution
    rw [hTJ]
    exact ls_exact hW₀
  have hid : ∀ᶠ t in nhds (0 : ℝ), (readMatrix P (ρ t)).transpose * readMatrix P (ρ t) *
      lsSolution P T (ρ t) = (readMatrix P (ρ t)).transpose * T := by
    filter_upwards [hev] with t ht
    have hu : IsUnit ((readMatrix P (ρ t)).transpose * readMatrix P (ρ t)).det :=
      isUnit_iff_ne_zero.2 ht
    unfold lsSolution
    calc _ = ((readMatrix P (ρ t)).transpose * readMatrix P (ρ t) *
          ((readMatrix P (ρ t)).transpose * readMatrix P (ρ t))⁻¹) *
            (readMatrix P (ρ t)).transpose * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hL := hQD.mul hYD
  have hR := hWD.transpose.mul (MatDeriv.const T 0)
  have hL' := MatDeriv.congr_eventually (hid.mono fun t ht => ht.symm) hL
  have hEq := hL'.unique hR
  simp only [hWD0, hY0, Matrix.mul_zero, add_zero] at hEq
  have hQY : W₀.transpose * W₀ * Y' = W₀.transpose * W₀ * (K * J₀) := by
    have h1 : W₀.transpose * W₀ * Y' =
        H.transpose * T - (H.transpose * W₀ + W₀.transpose * H) * J₀ := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact hEq
    rw [h1, hHW, hTJ]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hQu : IsUnit (W₀.transpose * W₀).det := isUnit_iff_ne_zero.2 (gram_det_ne W₀ hW₀)
  have hY'eq : Y' = K * J₀ := by
    calc Y' = (W₀.transpose * W₀)⁻¹ * (W₀.transpose * W₀ * Y') := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul]
      _ = (W₀.transpose * W₀)⁻¹ * (W₀.transpose * W₀ * (K * J₀)) := by rw [hQY]
      _ = K * J₀ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQu, Matrix.one_mul]
  have hGD := hYD.transpose.mul hYD
  simp only [hY0, hY'eq] at hGD
  have hGval : (K * J₀).transpose * J₀ + J₀.transpose * (K * J₀) = S := by
    rw [← hKK]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    abel
  have hσ : ∀ σ, HasDerivAt (fun t => symCoords (metricB T (readMatrix P (ρ t))) σ) (Sv σ) 0 := by
    intro σ
    induction σ using Sym2.ind with
    | h i k =>
      have h1 := ((hGD i k).div_const 2).add ((hGD k i).div_const 2)
      have h2 : HasDerivAt (fun t => symCoords (metricB T (readMatrix P (ρ t))) s(i, k))
          ((((K * J₀).transpose * J₀ + J₀.transpose * (K * J₀)) i k) / 2 +
            (((K * J₀).transpose * J₀ + J₀.transpose * (K * J₀)) k i) / 2) 0 :=
        h1.congr_of_eventuallyEq (hev.mono fun t ht => symCoords_metricB P T ht i k)
      rw [hGval] at h2
      have h3 : S i k / 2 + S k i / 2 = Sv s(i, k) := by
        have := congrFun hSc s(i, k)
        simp only [symCoords, Sym2.lift_mk] at this
        linarith
      rwa [h3] at h2
  have hBd' : HasFDerivAt (fun b : ReadBlock d V => symCoords (metricB T (readMatrix P b)))
      (fderiv ℝ (fun b : ReadBlock d V => symCoords (metricB T (readMatrix P b))) (γ, U))
      (ρ 0) := by
    rw [hρ0]
    exact hBd.hasFDerivAt
  have hcomp := hBd'.comp_hasDerivAt (0 : ℝ) hρd
  exact ⟨((0 : Fin d → ℝ), Vm), funext fun σ => (hasDerivAt_pi.1 hcomp σ).unique (hσ σ)⟩

end Surjective

/-! ### Theorem 519: the equality of the metrics in coordinates -/

section Coordinates
variable {d r : ℕ}

theorem symCoords_sub (M N : Matrix (Fin r) (Fin r) ℝ) :
    symCoords (M - N) = symCoords M - symCoords N := by
  funext σ
  induction σ using Sym2.ind with
  | h i k =>
    simp only [symCoords, Sym2.lift_mk, Matrix.sub_apply, Pi.sub_apply]
    ring

theorem symCoords_inj {M N : Matrix (Fin r) (Fin r) ℝ} (hM : M.transpose = M) (hN : N.transpose = N)
    (h : symCoords M = symCoords N) : M = N := by
  ext i k
  have h1 := congrFun h s(i, k)
  have h2 : M k i = M i k := congrFun (congrFun hM i) k
  have h3 : N k i = N i k := congrFun (congrFun hN i) k
  simp only [symCoords, Sym2.lift_mk] at h1
  linarith

theorem metricA_symm (J : Matrix (Fin d) (Fin r) ℝ) : (metricA J).transpose = metricA J := by
  unfold metricA
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem metricB_symm {κ : Type*} [Fintype κ] {T : Matrix κ (Fin r) ℝ} {W : Matrix κ (Fin d) ℝ}
    (hW : Function.Injective W.mulVec) : (metricB T W).transpose = metricB T W := by
  rw [metricB_closed hW]
  exact metricA_symm _

theorem right_injective {κ : Type*} [Fintype κ] {W : Matrix κ (Fin d) ℝ} {J : Matrix (Fin d) (Fin r) ℝ}
    (h : Function.Injective (W * J).mulVec) : Function.Injective J.mulVec := fun x y e => h (by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e])

end Coordinates

end
end LTIntRelease.LTInt.Ch5
