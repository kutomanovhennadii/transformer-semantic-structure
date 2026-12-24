/- Auxiliary lemmas for the proof of Theorem 421 (Section 4.6). They are not statements of the paper;
the statement is in `Section06.lean`. -/
import LTIntRelease.Chapter04.Section06.Definitions
import LTIntRelease.Chapter04.Core.Supplement

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u v w z

/-! ### Items 1, 2 and 7: removal by a projector -/

section Projector
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem removal_exact (R : RemovalData ι) (B : Submodule ℝ (ι → ℝ))
    (hB : ∀ x ∈ B, R.P.mulVec x ∈ B) :
    B.map (Matrix.toLin' (1 - R.P)) = B ⊓ LinearMap.ker (Matrix.toLin' R.P) := by
  have h1 : Matrix.toLin' (1 - R.P) = LinearMap.id - Matrix.toLin' R.P := by
    rw [map_sub, Matrix.toLin'_one]
  rw [h1]
  refine P03.projected_removal_exact B (Matrix.toLin' R.P) (fun x => ?_) (fun x hx => ?_)
  · simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, R.idem]
  · rw [Matrix.toLin'_apply]
    exact hB x hx

theorem vecMul_eq_zero_of_orth {P : Matrix ι ι ℝ} {d : ι → ℝ}
    (h : ∀ x : ι → ℝ, d ⬝ᵥ (P.mulVec x) = 0) : Matrix.vecMul d P = 0 := by
  funext i
  have := h (Pi.single i 1)
  simpa [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.single_apply] using this

theorem vecMul_smul_matrix (d : ι → ℝ) (c : ℝ) (M : Matrix ι ι ℝ) :
    Matrix.vecMul d (c • M) = c • Matrix.vecMul d M := by
  funext i
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem removal_align {κ : Type*} [Fintype κ] [DecidableEq κ] (R : RemovalData ι)
    (X S : Matrix κ ι ℝ) (A : Matrix κ κ ℝ) (hS : ∀ k, S k ∈ R.D₀) :
    (A * X + S) * (1 - R.P) = A * (X * (1 - R.P)) + S := by
  have hSP : S * R.P = 0 := by
    ext k j
    have := congrFun (vecMul_eq_zero_of_orth (R.orth (S k) (hS k))) j
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using this
  have h2 : S * (1 - R.P) = S := by rw [Matrix.mul_sub, Matrix.mul_one, hSP, sub_zero]
  rw [Matrix.add_mul, h2, Matrix.mul_assoc]

theorem vecMul_matrix {m : ℕ} (R : RemovalFamily ι m) (t : Fin m → ℝ) {d : ι → ℝ}
    (hd : d ∈ R.D₀) : Matrix.vecMul d (R.matrix t) = d := by
  have hP : ∀ i, Matrix.vecMul d (R.P i) = 0 := fun i => vecMul_eq_zero_of_orth (R.orth i d hd)
  unfold RemovalFamily.matrix
  rw [Matrix.vecMul_add, Matrix.vecMul_one]
  have : Matrix.vecMul d (∑ i, (t i - 1) • R.P i) = 0 := by
    refine Finset.sum_induction _ (fun M : Matrix ι ι ℝ => Matrix.vecMul d M = 0)
      (fun a b ha hb => by
        show Matrix.vecMul d (a + b) = 0
        rw [Matrix.vecMul_add, show Matrix.vecMul d a = 0 from ha,
          show Matrix.vecMul d b = 0 from hb, add_zero])
      (Matrix.vecMul_zero d) (fun i _ => ?_)
    show Matrix.vecMul d ((t i - 1) • R.P i) = 0
    rw [vecMul_smul_matrix, hP, smul_zero]
  rw [this, add_zero]

/-- Item 7: the table of states of the form `J z + C h(a)` is aligned by the whole family. -/
theorem family_aligns {m p q k : ℕ} (R : RemovalFamily ι m) (D : SupportDictionary p k)
    (s : ι → (Fin p → ℝ) × (Fin q → ℝ)) {W : Type z} [AddCommGroup W] [Module ℝ W]
    (J : (Fin q → ℝ) →ₗ[ℝ] W) (C : (Fin k → ℝ) →ₗ[ℝ] W)
    (g : (Fin p → ℝ) × (Fin q → ℝ) → W) (hg : ∀ a z, g (a, z) = J z + C (D.h a))
    (hD : ∀ j, (fun l => D.h (s l).1 j) ∈ R.D₀) (t : Fin m → ℝ) :
    (fun i => g (tableMul s (R.matrix t) i)) = tableMul (fun i => g (s i)) (R.matrix t) := by
  have key : ∀ u : ι → ℝ, u ∈ R.D₀ → ∀ i, ∑ l, u l * R.matrix t l i = u i := fun u hu i =>
    congrFun (vecMul_matrix R t hu) i
  have hH : ∀ i, ∑ l, R.matrix t l i • D.h (s l).1 = D.h (s i).1 := by
    intro i
    funext j
    have := key _ (hD j) i
    simpa [Finset.sum_apply, mul_comm] using this
  have hA : ∀ i, ∑ l, R.matrix t l i • (s l).1 = (s i).1 := by
    intro i
    funext j
    have := key _ (hD (D.coord j)) i
    simpa [Finset.sum_apply, mul_comm, D.h_coord] using this
  funext i
  have e : tableMul s (R.matrix t) i =
      ((s i).1, ∑ l, R.matrix t l i • (s l).2) := by
    refine Prod.ext ?_ ?_
    · simp [tableMul, Prod.fst_sum, hA i]
    · simp [tableMul, Prod.snd_sum]
  have h1 : ∀ l, g (s l) = J (s l).2 + C (D.h (s l).1) := fun l => hg (s l).1 (s l).2
  rw [e, hg]
  simp only [tableMul]
  simp only [h1, smul_add, Finset.sum_add_distrib]
  have a1 : ∑ l, R.matrix t l i • J (s l).2 = J (∑ l, R.matrix t l i • (s l).2) := by
    simp [map_sum, map_smul]
  have a2 : ∑ l, R.matrix t l i • C (D.h (s l).1) = C (D.h (s i).1) := by
    conv_rhs => rw [← hH i]
    simp [map_sum, map_smul]
  rw [a1, a2]

end Projector

/-! ### Item 3: the criterion `g(a, z) = J z + C h(a)` -/

section Criterion

theorem rankOneRemoval_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (f : ι → ℝ) (s : ι → E) (i : ι) :
    rankOneRemoval f s i = s i - ((∑ l, f l ^ 2)⁻¹ * f i) • ∑ l, f l • s l := by
  have h1 : ∑ l, ((1 : Matrix ι ι ℝ) l i) • s l = s i := by
    simp [Matrix.one_apply, ite_smul]
  have h2 : ∑ l, (rankOneProjector f l i) • s l = ((∑ l, f l ^ 2)⁻¹ * f i) • ∑ l, f l • s l := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [rankOneProjector, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, smul_smul]
    congr 1
    ring
  simp only [rankOneRemoval, tableMul, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, h1, h2]

theorem sum_sq_ne_zero {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : f ≠ 0) : ∑ l, f l ^ 2 ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  have h1 : f i ^ 2 ≤ ∑ l, f l ^ 2 :=
    Finset.single_le_sum (f := fun l => f l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : 0 < f i ^ 2 := by
    have : f i ≠ 0 := hi
    positivity
  exact ne_of_gt (lt_of_lt_of_le h2 h1)

theorem orthToRows_iff {ι : Type*} [Fintype ι] {p k : ℕ} (D : SupportDictionary p k)
    (a : ι → (Fin p → ℝ)) (f : ι → ℝ) :
    OrthToRows D a f ↔ ∀ j, ∑ l, f l * D.h (a l) j = 0 := by
  constructor
  · intro h j
    have := h (fun l => D.h (a l) j) (Submodule.subset_span ⟨j, rfl⟩)
    simpa [dotProduct] using this
  · intro h d hd
    let Φ : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ l, f l • LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) l
    have hΦ : ∀ d, Φ d = f ⬝ᵥ d := by
      intro d
      simp [Φ, dotProduct]
    have hle : dictionaryRows D a ≤ LinearMap.ker Φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hΦ]
      simpa [dotProduct] using h j
    have := hle hd
    rwa [LinearMap.mem_ker, hΦ] at this

theorem finsupp_sum_fin {α : Type*} {M : Type*} [AddCommMonoid M] [Module ℝ M] (v : α →₀ ℝ)
    (φ : α → M) :
    v.sum (fun a c => c • φ a) = ∑ l : Fin v.support.card,
      v (v.support.equivFin.symm l).1 • φ (v.support.equivFin.symm l).1 := by
  rw [Finsupp.sum, ← Finset.sum_coe_sort v.support (fun a => v a • φ a)]
  exact (Equiv.sum_comp v.support.equivFin.symm (fun x : v.support => v x • φ x)).symm

theorem factor_through {V U W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U]
    [Module ℝ U] [AddCommGroup W] [Module ℝ W] (Λ : V →ₗ[ℝ] U) (Γ : V →ₗ[ℝ] W)
    (h : LinearMap.ker Λ ≤ LinearMap.ker Γ) : ∃ C : U →ₗ[ℝ] W, C.comp Λ = Γ := by
  let C₀ : LinearMap.range Λ →ₗ[ℝ] W :=
    ((LinearMap.ker Λ).liftQ Γ h).comp (Λ.quotKerEquivRange.symm : _ →ₗ[ℝ] _)
  obtain ⟨C, hC⟩ := LinearMap.exists_extend C₀
  refine ⟨C, LinearMap.ext fun v => ?_⟩
  have e : Λ.quotKerEquivRange.symm ⟨Λ v, v, rfl⟩ = Submodule.Quotient.mk v :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (LinearMap.quotKerEquivRange_apply_mk Λ v).symm)
  have h1 := LinearMap.congr_fun hC ⟨Λ v, v, rfl⟩
  change C (Λ v) = C₀ ⟨Λ v, v, rfl⟩ at h1
  rw [LinearMap.comp_apply, h1]
  change ((LinearMap.ker Λ).liftQ Γ h) (Λ.quotKerEquivRange.symm ⟨Λ v, v, rfl⟩) = Γ v
  rw [e]
  rfl

variable {p q k : ℕ}

theorem removal_commutes (D : SupportDictionary p k) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (J : (Fin q → ℝ) →ₗ[ℝ] W) (C : (Fin k → ℝ) →ₗ[ℝ] W) (g : (Fin p → ℝ) × (Fin q → ℝ) → W)
    (hg : ∀ a z, g (a, z) = J z + C (D.h a)) {n : ℕ} (s : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (f : Fin n → ℝ) (hO : OrthToRows D (fun i => (s i).1) f) :
    (fun i => g (rankOneRemoval f s i)) = rankOneRemoval f (fun i => g (s i)) := by
  have hrows := (orthToRows_iff D _ f).1 hO
  have hH : ∑ l, f l • D.h (s l).1 = 0 := by
    funext j
    simpa [Finset.sum_apply] using hrows j
  have hT1 : ∑ l, f l • (s l).1 = 0 := by
    funext j
    have := hrows (D.coord j)
    simpa [Finset.sum_apply, D.h_coord] using this
  funext i
  rw [rankOneRemoval_apply, rankOneRemoval_apply]
  have e : s i - ((∑ l, f l ^ 2)⁻¹ * f i) • ∑ l, f l • s l =
      ((s i).1, (s i).2 - ((∑ l, f l ^ 2)⁻¹ * f i) • ∑ l, f l • (s l).2) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, hT1]
    · simp [Prod.snd_sum]
  have h1 : ∀ l, g (s l) = J (s l).2 + C (D.h (s l).1) := fun l => hg (s l).1 (s l).2
  have h2 : ∑ l, f l • C (D.h (s l).1) = 0 := by
    have := congrArg C hH
    simpa [map_sum, map_smul] using this
  have hsum : ∑ l, f l • g (s l) = J (∑ l, f l • (s l).2) := by
    simp only [h1, smul_add, Finset.sum_add_distrib, h2, add_zero]
    rw [map_sum]
    simp [map_smul]
  rw [e, hg, h1 i, hsum, map_sub, map_smul]
  abel

theorem rankOneRemoval_two {E : Type*} [AddCommGroup E] [Module ℝ E] (s0 s1 : E) :
    rankOneRemoval (ι := Fin 2) ![(1 : ℝ), -1] ![s0, s1] 0 = (1 / 2 : ℝ) • (s0 + s1) := by
  rw [rankOneRemoval_apply]
  simp [Fin.sum_univ_two]
  module

theorem rankOneRemoval_four {E : Type*} [AddCommGroup E] [Module ℝ E] (s0 s1 s2 s3 : E) :
    rankOneRemoval (ι := Fin 4) ![(1 : ℝ), -1, 1, -1] ![s0, s1, s2, s3] 2 =
      s2 - (1 / 4 : ℝ) • (s0 - s1 + s2 - s3) := by
  rw [rankOneRemoval_apply]
  simp [Fin.sum_univ_four]
  norm_num
  module

theorem criterion_forward (D : SupportDictionary p k) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (g : (Fin p → ℝ) × (Fin q → ℝ) → W) (hg : Continuous g)
    (hinj : Function.Injective g)
    (H : ∀ (n : ℕ) (s : Fin n → (Fin p → ℝ) × (Fin q → ℝ)) (f : Fin n → ℝ), f ≠ 0 →
      OrthToRows D (fun i => (s i).1) f →
      (fun i => g (rankOneRemoval f s i)) = rankOneRemoval f (fun i => g (s i))) :
    ∃ (J : (Fin q → ℝ) →ₗ[ℝ] W) (C : (Fin k → ℝ) →ₗ[ℝ] W), Function.Injective J ∧
      ∀ a z, g (a, z) = J z + C (D.h a) := by
  -- the midpoint relation in `z`
  have mid : ∀ a z1 z2, g (a, (1 / 2 : ℝ) • (z1 + z2)) = (1 / 2 : ℝ) • (g (a, z1) + g (a, z2)) := by
    intro a z1 z2
    have hO : OrthToRows D (fun i : Fin 2 => (![(a, z1), (a, z2)] i).1) ![(1 : ℝ), -1] := by
      rw [orthToRows_iff]
      intro j
      simp [Fin.sum_univ_two]
    have hne : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0
      simp at this
    have := congrFun (H 2 ![(a, z1), (a, z2)] ![1, -1] hne hO) 0
    have e1 : (fun i : Fin 2 => g (![(a, z1), (a, z2)] i)) = ![g (a, z1), g (a, z2)] := by
      funext i
      fin_cases i <;> rfl
    rw [e1, rankOneRemoval_two, rankOneRemoval_two] at this
    have e2 : (1 / 2 : ℝ) • ((a, z1) + (a, z2)) = (a, (1 / 2 : ℝ) • (z1 + z2)) :=
      Prod.ext (by simp <;> module) (by simp)
    rwa [e2] at this
  have add : ∀ a z1 z2, g (a, z1 + z2) + g (a, 0) = g (a, z1) + g (a, z2) := by
    intro a z1 z2
    have hA := mid a (z1 + z2) 0
    have hB := mid a z1 z2
    rw [add_zero, hB] at hA
    exact smul_right_injective W (by norm_num : (1 / 2 : ℝ) ≠ 0) hA.symm
  have lin : ∀ a, ∃ Ja : (Fin q → ℝ) →ₗ[ℝ] W, ∀ z, g (a, z) = g (a, 0) + Ja z := by
    intro a
    let ψ : (Fin q → ℝ) →+ W :=
      { toFun := fun z => g (a, z) - g (a, 0)
        map_zero' := by simp
        map_add' := fun z1 z2 => by
          show g (a, z1 + z2) - g (a, 0) = (g (a, z1) - g (a, 0)) + (g (a, z2) - g (a, 0))
          rw [eq_sub_of_add_eq (add a z1 z2)]
          abel }
    have hψ : Continuous ψ := by
      show Continuous fun z => g (a, z) - g (a, 0)
      fun_prop
    refine ⟨(ψ.toRealLinearMap hψ).toLinearMap, fun z => ?_⟩
    show g (a, z) = g (a, 0) + (g (a, z) - g (a, 0))
    abel
  choose Jf hJf using lin
  -- the linear part does not depend on the support
  have same : ∀ a b v, Jf b v = Jf a v := by
    intro a b v
    have hO : OrthToRows D (fun i : Fin 4 => (![(a, v), (a, 0), (b, 0), (b, 0)] i).1)
        ![(1 : ℝ), -1, 1, -1] := by
      rw [orthToRows_iff]
      intro j
      simp [Fin.sum_univ_four]
    have hne : (![(1 : ℝ), -1, 1, -1] : Fin 4 → ℝ) ≠ 0 := fun h => by
      have := congrFun h 0
      simp at this
    have T := congrFun (H 4 ![(a, v), (a, 0), (b, 0), (b, 0)] ![1, -1, 1, -1] hne hO) 2
    have e1 : (fun i : Fin 4 => g (![(a, v), (a, 0), (b, 0), (b, 0)] i)) =
        ![g (a, v), g (a, 0), g (b, 0), g (b, 0)] := by
      funext i
      fin_cases i <;> rfl
    rw [e1, rankOneRemoval_four, rankOneRemoval_four] at T
    have e2 : ((b, (0 : Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ)) -
        (1 / 4 : ℝ) • ((a, v) - (a, 0) + (b, 0) - (b, 0)) = (b, (-(1 / 4 : ℝ)) • v) :=
      Prod.ext (by simp <;> module) (by simp <;> module)
    have e3 : g (a, v) - g (a, 0) + g (b, 0) - g (b, 0) = Jf a v := by
      rw [hJf a v]
      abel
    rw [e2, e3, hJf b, map_smul, sub_eq_add_neg] at T
    have h4 := add_left_cancel T
    rw [neg_smul, neg_inj] at h4
    exact smul_right_injective W (by norm_num : (1 / 4 : ℝ) ≠ 0) h4
  -- the part depending on the support is linear in the dictionary
  have hγ : ∀ (n : ℕ) (a : Fin n → Fin p → ℝ) (f : Fin n → ℝ), ∑ l, f l • D.h (a l) = 0 →
      ∑ l, f l • g (a l, 0) = 0 := by
    intro n a f hsum
    by_cases hf : f = 0
    · subst hf
      simp
    have hrows : ∀ j, ∑ l, f l * D.h (a l) j = 0 := fun j => by
      simpa [Finset.sum_apply] using congrFun hsum j
    have hO : OrthToRows D (fun i => (((a i, (0 : Fin q → ℝ)) :
        (Fin p → ℝ) × (Fin q → ℝ))).1) f := (orthToRows_iff D _ f).2 hrows
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    have T := congrFun (H n (fun i => (a i, (0 : Fin q → ℝ))) f hf hO) i
    have hT0 : ∑ l, f l • ((a l, (0 : Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ)) = 0 := by
      refine Prod.ext ?_ (by simp [Prod.snd_sum])
      funext j
      have := hrows (D.coord j)
      simpa [Prod.fst_sum, Finset.sum_apply, D.h_coord] using this
    rw [rankOneRemoval_apply, hT0, smul_zero, sub_zero, rankOneRemoval_apply] at T
    have h1 := sub_eq_self.1 T.symm
    have hc : (∑ l, f l ^ 2)⁻¹ * f i ≠ 0 :=
      mul_ne_zero (inv_ne_zero (sum_sq_ne_zero hf)) hi
    exact (smul_eq_zero.1 h1).resolve_left hc
  let Λ : ((Fin p → ℝ) →₀ ℝ) →ₗ[ℝ] (Fin k → ℝ) := Finsupp.linearCombination ℝ D.h
  let Γ : ((Fin p → ℝ) →₀ ℝ) →ₗ[ℝ] W := Finsupp.linearCombination ℝ (fun a => g (a, 0))
  have hk : LinearMap.ker Λ ≤ LinearMap.ker Γ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [Λ, Γ, Finsupp.linearCombination_apply] at hv ⊢
    rw [finsupp_sum_fin v D.h] at hv
    rw [finsupp_sum_fin v (fun a => g (a, 0))]
    exact hγ _ (fun l => (v.support.equivFin.symm l).1) (fun l => v _) hv
  obtain ⟨C, hC⟩ := factor_through Λ Γ hk
  have hCa : ∀ a, C (D.h a) = g (a, 0) := fun a => by
    have := LinearMap.congr_fun hC (Finsupp.single a 1)
    simpa [Λ, Γ] using this
  have hfinal : ∀ a z, g (a, z) = Jf 0 z + C (D.h a) := fun a z => by
    rw [hJf a z, same 0 a z, hCa]
    exact add_comm _ _
  refine ⟨Jf 0, C, ?_, hfinal⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : g (0, z) = g (0, 0) := by rw [hfinal 0 z, hfinal 0 0, hz, map_zero]
  exact (Prod.mk.inj (hinj h1)).2

end Criterion

/-! ### Items 5 and 6: mixed contrasts -/

section Contrasts
variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem alt_cancel {α : Type*} [DecidableEq α] (S : Finset α) (x : α) (hx : x ∈ S)
    (u : Finset α → V) (hu : ∀ T ⊆ S.erase x, u (insert x T) = u T) :
    ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • u T = 0 := by
  obtain ⟨S', hxS', rfl⟩ : ∃ S', x ∉ S' ∧ S = insert x S' :=
    ⟨S.erase x, Finset.not_mem_erase x S, (Finset.insert_erase hx).symm⟩
  rw [Finset.erase_insert hxS'] at hu
  rw [Finset.sum_powerset_insert hxS', ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTS : T ⊆ S' := Finset.mem_powerset.1 hT
  have hxT : x ∉ T := fun h => hxS' (hTS h)
  rw [hu T hTS, Finset.card_insert_of_not_mem hxT, Finset.card_insert_of_not_mem hxS']
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card hTS)
  rw [hd]
  have h1 : T.card + d + 1 - T.card = d + 1 := by omega
  have h2 : T.card + d + 1 - (T.card + 1) = d := by omega
  rw [h1, h2, ← add_smul]
  have : ((-1 : ℝ) ^ (d + 1) + (-1) ^ d) = 0 := by
    rw [pow_succ]
    ring
  rw [this, zero_smul]

theorem mixedContrast_affine (Adm : Set (Fin m → ℝ))
    (hAdm : ∀ t ∈ Adm, ∀ T : Finset (Fin m), anchor T t ∈ Adm) (Y : (Fin m → ℝ) → V) (c₀ : V)
    (c : Fin m → V) (hY : ∀ t ∈ Adm, Y t = c₀ + ∑ i, (t i - 1) • c i) (S : Finset (Fin m))
    (hS : 2 ≤ S.card) (t : Fin m → ℝ) (ht : t ∈ Adm) : mixedContrast Y S t = 0 := by
  have hY' : ∀ T ∈ S.powerset,
      Y (anchor T t) = c₀ + ∑ i, (if i ∈ T then t i - 1 else 0) • c i := by
    intro T _
    rw [hY _ (hAdm t ht T)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold anchor
    split_ifs <;> simp
  have h1 : ∀ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • Y (anchor T t) =
      ((-1 : ℝ) ^ (S.card - T.card)) • c₀ +
        ∑ i, ((-1 : ℝ) ^ (S.card - T.card)) • ((if i ∈ T then t i - 1 else 0) • c i) := by
    intro T hT
    rw [hY' T hT, smul_add, Finset.smul_sum]
  obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  unfold mixedContrast
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  have h0 : ∑ T ∈ S.powerset, ((-1 : ℝ) ^ (S.card - T.card)) • c₀ = 0 :=
    alt_cancel S x hx (fun _ => c₀) (fun _ _ => rfl)
  rw [h0, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · obtain ⟨y, hy, hyi⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
    exact alt_cancel S y hy (fun T => (if i ∈ T then t i - 1 else 0) • c i)
      (fun T _ => by simp [Finset.mem_insert, Ne.symm hyi])
  · refine Finset.sum_eq_zero fun T hT => ?_
    have : i ∉ T := fun h => hi (Finset.mem_powerset.1 hT h)
    simp [this]

theorem mixedContrast_align (Adm : Set (Fin m → ℝ))
    (hAdm : ∀ t ∈ Adm, ∀ T : Finset (Fin m), anchor T t ∈ Adm) {𝕏 𝕏' : Type*}
    (Xf : (Fin m → ℝ) → 𝕏) (Xf' : (Fin m → ℝ) → 𝕏') (e : 𝕏 → 𝕏') (r : 𝕏 → V) (r' : 𝕏' → V)
    (hX : ∀ t ∈ Adm, Xf' t = e (Xf t)) (hr : ∀ x, r' (e x) = r x) (S : Finset (Fin m))
    (t : Fin m → ℝ) (ht : t ∈ Adm) :
    mixedContrast (fun t => r' (Xf' t)) S t = mixedContrast (fun t => r (Xf t)) S t := by
  unfold mixedContrast
  refine Finset.sum_congr rfl fun T _ => ?_
  beta_reduce
  rw [hX _ (hAdm t ht T), hr]

theorem mixedContrast_linear {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (L : V →ₗ[ℝ] V')
    (Y : (Fin m → ℝ) → V) (S : Finset (Fin m)) (t : Fin m → ℝ) :
    mixedContrast (fun t => L (Y t)) S t = L (mixedContrast Y S t) := by
  unfold mixedContrast
  rw [map_sum]
  exact Finset.sum_congr rfl fun T _ => (map_smul L _ _).symm

end Contrasts

end

end LTIntRelease.LTInt.Ch4
