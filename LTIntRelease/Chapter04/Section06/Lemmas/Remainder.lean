/- Auxiliary lemmas for the proof of Theorem 418 (Section 4.6). They are not statements of the paper;
the statement is in `Section06.lean`. -/
import LTIntRelease.Chapter04.Section06.Definitions
import LTIntRelease.Chapter04.Section06.Lemmas.Removal

namespace LTIntRelease.LTInt.Ch4
noncomputable section
universe u z

/-! ### Item 2: determination by the natural table -/

section Determined
variable {X : Type u}

theorem transition_mk (A : Subalgebra ℝ (X → ℝ)) (N I : Set X) (f : A) :
    naturalTransition A N I ((vanishing A (N ∪ I)).mkQ f) = (vanishing A N).mkQ f := rfl

theorem determined_iff (A : Subalgebra ℝ (X → ℝ)) (N I : Set X) {M : Type z} [AddCommGroup M]
    [Module ℝ M] (ℓ : (A ⧸ vanishing A (N ∪ I)) →ₗ[ℝ] M) :
    DeterminedByNatural A N I ℓ ↔ ∀ r ∈ naturalRemainder A N I, ℓ r = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ r hr
    obtain ⟨f, hf, rfl⟩ := hr
    have h0 : (vanishing A N).mkQ f = 0 := (Submodule.Quotient.mk_eq_zero _).2 hf
    change φ (naturalTransition A N I ((vanishing A (N ∪ I)).mkQ f)) = 0
    rw [transition_mk, h0, map_zero]
  · intro h
    have hker : vanishing A N ≤ LinearMap.ker (ℓ.comp (vanishing A (N ∪ I)).mkQ) :=
      fun f hf => h _ ⟨f, hf, rfl⟩
    refine ⟨(vanishing A N).liftQ _ hker, ?_⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    change ℓ ((vanishing A (N ∪ I)).mkQ f) =
      (vanishing A N).liftQ _ hker (naturalTransition A N I ((vanishing A (N ∪ I)).mkQ f))
    rw [transition_mk]
    rfl

end Determined

/-! ### Items 3 and 4: finitely many points of `ℝ^ι` -/

section Points
variable {ι : Type} [Fintype ι] [DecidableEq (ι → ℝ)]

/-- The squared distance to the point `q`, a polynomial. -/
def sqDist (q : ι → ℝ) : (ι → ℝ) → ℝ := fun x => ∑ i, (x i - q i) ^ 2

theorem sqDist_self (q : ι → ℝ) : sqDist q q = 0 := by simp [sqDist]

theorem sqDist_ne_zero {q p : ι → ℝ} (h : q ≠ p) : sqDist q p ≠ 0 := by
  intro h0
  apply h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (p i - q i)).1 h0
  funext i
  have hi := this i (Finset.mem_univ i)
  have : p i - q i = 0 := by simpa using hi
  linarith

theorem sqDist_mem (q : ι → ℝ) : sqDist q ∈ polynomialAlgebra ι := by
  have h : sqDist q = ∑ i, ((fun x : ι → ℝ => x i) - algebraMap ℝ ((ι → ℝ) → ℝ) (q i)) ^ 2 := by
    funext x
    simp [sqDist, Finset.sum_apply, Pi.algebraMap_apply]
  rw [h]
  have hi : ∀ i, (fun x : ι → ℝ => x i) ∈ polynomialAlgebra ι := fun i =>
    Algebra.subset_adjoin (Set.mem_range_self (f := fun i : ι => fun x : ι → ℝ => x i) i)
  exact sum_mem fun i _ => pow_mem (sub_mem (hi i) (Subalgebra.algebraMap_mem _ _)) 2

/-- The Lagrange function of the point `p` on the finite set `S`: a polynomial equal to `1` at `p`
and to `0` at the other points of `S`. -/
def lagrange (S : Finset (ι → ℝ)) (p : ι → ℝ) : (ι → ℝ) → ℝ :=
  (∏ q ∈ S.erase p, (sqDist q p)⁻¹) • ∏ q ∈ S.erase p, sqDist q

theorem lagrange_mem (S : Finset (ι → ℝ)) (p : ι → ℝ) : lagrange S p ∈ polynomialAlgebra ι :=
  Subalgebra.smul_mem _ (prod_mem fun q _ => sqDist_mem q) _

theorem lagrange_self (S : Finset (ι → ℝ)) (p : ι → ℝ) : lagrange S p p = 1 := by
  simp only [lagrange, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun q hq =>
    inv_mul_cancel₀ (sqDist_ne_zero (Finset.mem_erase.1 hq).1)

theorem lagrange_other {S : Finset (ι → ℝ)} {p q : ι → ℝ} (hq : q ∈ S) (hqp : q ≠ p) :
    lagrange S p q = 0 := by
  simp only [lagrange, Pi.smul_apply, smul_eq_mul, Finset.prod_apply]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hqp, hq⟩) (sqDist_self q))

theorem lagrange_eq_ite {S : Finset (ι → ℝ)} {p q : ι → ℝ} (hq : q ∈ S) :
    lagrange S p q = if q = p then 1 else 0 := by
  by_cases h : q = p
  · subst h
    simp [lagrange_self]
  · simp [h, lagrange_other hq h]

theorem lagrange_mem_vanishing (A : Subalgebra ℝ ((ι → ℝ) → ℝ)) (hA : polynomialAlgebra ι ≤ A)
    (N I : Finset (ι → ℝ)) {p : ι → ℝ} (hp : p ∈ I \ N) :
    (⟨lagrange (N ∪ I) p, hA (lagrange_mem _ _)⟩ : A) ∈ vanishing A (N : Set (ι → ℝ)) := by
  rw [mem_vanishing]
  intro x hx
  have hx' : x ∈ N := Finset.mem_coe.1 hx
  have hxp : x ≠ p := fun h => (Finset.mem_sdiff.1 hp).2 (h ▸ hx')
  exact lagrange_other (Finset.mem_union_left _ hx') hxp

/-- The evaluation of `J_N` at the points of `I \ N`. -/
def evalOutside (A : Subalgebra ℝ ((ι → ℝ) → ℝ)) (N I : Finset (ι → ℝ)) :
    vanishing A (N : Set (ι → ℝ)) →ₗ[ℝ] (((I : Set (ι → ℝ)) \ (N : Set (ι → ℝ)) : Set (ι → ℝ)) → ℝ) :=
  LinearMap.pi fun p => (LinearMap.proj (R := ℝ) (φ := fun _ : ι → ℝ => ℝ) p.1).comp
    (A.val.toLinearMap.comp (vanishing A (N : Set (ι → ℝ))).subtype)

theorem evalOutside_apply (A : Subalgebra ℝ ((ι → ℝ) → ℝ)) (N I : Finset (ι → ℝ))
    (f : vanishing A (N : Set (ι → ℝ))) (p) : evalOutside A N I f p = f.1.1 p.1 := rfl

theorem evalOutside_surjective (A : Subalgebra ℝ ((ι → ℝ) → ℝ)) (hA : polynomialAlgebra ι ≤ A)
    (N I : Finset (ι → ℝ)) : Function.Surjective (evalOutside A N I) := by
  intro t
  let t' : (ι → ℝ) → ℝ := fun x =>
    if h : x ∈ ((I : Set (ι → ℝ)) \ (N : Set (ι → ℝ))) then t ⟨x, h⟩ else 0
  let F : (ι → ℝ) → ℝ := ∑ p ∈ I \ N, t' p • lagrange (N ∪ I) p
  have hFA : F ∈ A := sum_mem fun p _ => Subalgebra.smul_mem _ (hA (lagrange_mem _ _)) _
  have hzero : ∀ x ∈ N ∪ I, ∀ p ∈ I \ N, x ≠ p → lagrange (N ∪ I) p x = 0 :=
    fun x hx p _ hxp => lagrange_other hx hxp
  have hFN : ∀ x ∈ (N : Set (ι → ℝ)), F x = 0 := by
    intro x hx
    have hx' : x ∈ N := Finset.mem_coe.1 hx
    simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hxp : x ≠ p := fun h => (Finset.mem_sdiff.1 hp).2 (h ▸ hx')
    rw [hzero x (Finset.mem_union_left _ hx') p hp hxp, mul_zero]
  refine ⟨⟨⟨F, hFA⟩, hFN⟩, ?_⟩
  funext p
  have hp : p.1 ∈ I \ N :=
    Finset.mem_sdiff.2 ⟨Finset.mem_coe.1 p.2.1, fun h => p.2.2 (Finset.mem_coe.2 h)⟩
  rw [evalOutside_apply]
  change F p.1 = t p
  simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p.1]
  · rw [lagrange_self, mul_one]
    simp only [t']
    rw [dif_pos p.2]
  · intro q hq hqp
    rw [lagrange_other (Finset.mem_union_right _ (Finset.mem_sdiff.1 hp).1) (Ne.symm hqp), mul_zero]
  · intro h
    exact absurd hp h

/-- The range of a linear map is isomorphic to the target of a surjection with the same kernel. -/
theorem equiv_of_same_kernel {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [AddCommGroup U] [Module ℝ U] (g : V →ₗ[ℝ] W) (e : V →ₗ[ℝ] U)
    (he : Function.Surjective e) (h : LinearMap.ker g = LinearMap.ker e) (q : Submodule ℝ W)
    (hq : q = LinearMap.range g) : Nonempty (q ≃ₗ[ℝ] U) := by
  subst hq
  exact ⟨g.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ h).trans (e.quotKerEquivOfSurjective he))⟩

/-- The image of `P` in the quotient by `Q` is isomorphic to the target of a surjection of `P` whose kernel
is `P ⊓ Q`. -/
theorem quotient_image_equiv {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    (P Q : Submodule ℝ V) (e : P →ₗ[ℝ] U) (he : Function.Surjective e)
    (h : ∀ f : P, f.1 ∈ Q ↔ e f = 0) : Nonempty (P.map Q.mkQ ≃ₗ[ℝ] U) := by
  refine equiv_of_same_kernel (Q.mkQ.comp P.subtype) e he ?_ _ ?_
  · ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← h f]
    exact Submodule.Quotient.mk_eq_zero _
  · rw [LinearMap.range_comp, Submodule.range_subtype]

/-- Item 3: the natural remainder is isomorphic to `ℝ^{I \ N}`. -/
theorem remainder_equiv (A : Subalgebra ℝ ((ι → ℝ) → ℝ)) (hA : polynomialAlgebra ι ≤ A)
    (N I : Finset (ι → ℝ)) :
    Nonempty (naturalRemainder A (N : Set (ι → ℝ)) (I : Set (ι → ℝ)) ≃ₗ[ℝ]
      ((((I : Set (ι → ℝ)) \ (N : Set (ι → ℝ)) : Set (ι → ℝ))) → ℝ)) := by
  refine quotient_image_equiv (vanishing A (N : Set (ι → ℝ)))
    (vanishing A ((N : Set (ι → ℝ)) ∪ (I : Set (ι → ℝ)))) (evalOutside A N I)
    (evalOutside_surjective A hA N I) fun f => ⟨fun hm => ?_, fun h0 => ?_⟩
  · funext p
    rw [evalOutside_apply]
    exact (mem_vanishing.1 hm) p.1 (Or.inr p.2.1)
  · refine mem_vanishing.2 fun x hx => ?_
    rcases hx with hxN | hxI
    · exact (mem_vanishing.1 f.2) x hxN
    · by_cases hxN : x ∈ (N : Set (ι → ℝ))
      · exact (mem_vanishing.1 f.2) x hxN
      · have := congrFun h0 ⟨x, ⟨hxI, hxN⟩⟩
        rw [evalOutside_apply] at this
        exact this

theorem combination_apply {X : Type u} (A : Subalgebra ℝ (X → ℝ)) {κ : Type*} [Fintype κ]
    (x : κ → X) (c : κ → ℝ) (f : A) : combination A x c f = ∑ k, c k * f.1 (x k) := by
  simp [combination]

theorem mem_union_of_coe {N I : Finset (ι → ℝ)} {y : ι → ℝ}
    (h : y ∈ (N : Set (ι → ℝ)) ∪ (I : Set (ι → ℝ))) : y ∈ N ∪ I :=
  Finset.mem_coe.1 (by rw [Finset.coe_union]; exact h)

/-- Item 4: a finite linear combination of values is determined by the natural table iff the total
coefficient of every point of `I \ N` is zero. -/
theorem combination_determined_iff (A : Subalgebra ℝ ((ι → ℝ) → ℝ)) (hA : polynomialAlgebra ι ≤ A)
    (N I : Finset (ι → ℝ)) {κ : Type} [Fintype κ] (x : κ → (ι → ℝ)) (c : κ → ℝ)
    (hx : ∀ k, x k ∈ (N : Set (ι → ℝ)) ∪ (I : Set (ι → ℝ))) :
    DeterminedByNatural A (N : Set (ι → ℝ)) (I : Set (ι → ℝ))
        (combinationResponse A (N : Set (ι → ℝ)) (I : Set (ι → ℝ)) x c hx) ↔
      ∀ p ∈ (I : Set (ι → ℝ)) \ (N : Set (ι → ℝ)), ∑ k, (if x k = p then c k else 0) = 0 := by
  rw [determined_iff]
  constructor
  · intro h p hp
    have hp' : p ∈ I \ N := by simpa using hp
    let Fp : A := ⟨lagrange (N ∪ I) p, hA (lagrange_mem _ _)⟩
    have hr : (vanishing A ((N : Set (ι → ℝ)) ∪ (I : Set (ι → ℝ)))).mkQ Fp ∈
        naturalRemainder A (N : Set (ι → ℝ)) (I : Set (ι → ℝ)) :=
      ⟨Fp, lagrange_mem_vanishing A hA N I hp', rfl⟩
    have h0 := h _ hr
    change combination A x c Fp = 0 at h0
    rw [combination_apply] at h0
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h0
    change _ = c k * lagrange (N ∪ I) p (x k)
    rw [lagrange_eq_ite (mem_union_of_coe (hx k))]
    split_ifs <;> simp
  · intro h r hr
    obtain ⟨f, hf, rfl⟩ := hr
    change combination A x c f = 0
    rw [combination_apply]
    have key : ∀ k, c k * f.1 (x k) = ∑ p ∈ I \ N, (if x k = p then c k else 0) * f.1 p := by
      intro k
      by_cases hk : x k ∈ I \ N
      · rw [Finset.sum_eq_single (x k)]
        · simp
        · intro p _ hpk
          simp [Ne.symm hpk]
        · intro h'
          exact absurd hk h'
      · have hxN : x k ∈ N := by
          rcases Finset.mem_union.1 (mem_union_of_coe (hx k)) with hN | hI
          · exact hN
          · by_cases hN : x k ∈ N
            · exact hN
            · exact absurd (Finset.mem_sdiff.2 ⟨hI, hN⟩) hk
        have h0 : f.1 (x k) = 0 := (mem_vanishing.1 hf) _ (Finset.mem_coe.2 hxN)
        rw [h0, mul_zero]
        symm
        refine Finset.sum_eq_zero fun p hp => ?_
        have : x k ≠ p := fun h' => hk (h' ▸ hp)
        simp [this]
    rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [← Finset.sum_mul, h p (by simpa using hp), zero_mul]

end Points

/-! ### Item 6: the map between row spaces -/

section Rows
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

theorem rowSpace_mul_unit [DecidableEq m] (Y : Matrix m n ℝ) {A : Matrix m m ℝ} (hA : IsUnit A) :
    rowSpace (A * Y) = rowSpace Y := by
  obtain ⟨U, rfl⟩ := hA
  ext v
  simp only [rowSpace, LinearMap.mem_range, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨Matrix.vecMul w (U : Matrix m m ℝ), by rw [Matrix.vecMul_vecMul]⟩
  · rintro ⟨w, rfl⟩
    refine ⟨Matrix.vecMul w ((U⁻¹ : (Matrix m m ℝ)ˣ) : Matrix m m ℝ), ?_⟩
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem rowSpace_map [DecidableEq m] (Y : Matrix m n ℝ) (C : Matrix m p ℝ)
    (h : ∀ w w' : m → ℝ, Matrix.vecMul w Y = Matrix.vecMul w' Y →
      Matrix.vecMul w C = Matrix.vecMul w' C) :
    ∃ L : rowSpace Y →ₗ[ℝ] rowSpace C,
      (∀ w : m → ℝ, ((L ⟨Matrix.vecMul w Y, w, rfl⟩ : rowSpace C) : p → ℝ) = Matrix.vecMul w C) ∧
      (∀ L' : rowSpace Y →ₗ[ℝ] rowSpace C,
        (∀ w : m → ℝ, ((L' ⟨Matrix.vecMul w Y, w, rfl⟩ : rowSpace C) : p → ℝ) =
          Matrix.vecMul w C) → L' = L) ∧
      ∀ A : Matrix m m ℝ, IsUnit A → rowSpace (A * Y) = rowSpace Y ∧
        rowSpace (A * C) = rowSpace C ∧
        ∀ (w : m → ℝ) (h : Matrix.vecMul w (A * Y) ∈ rowSpace Y),
          ((L ⟨Matrix.vecMul w (A * Y), h⟩ : rowSpace C) : p → ℝ) = Matrix.vecMul w (A * C) := by
  have hker : LinearMap.ker Y.vecMulLinear ≤ LinearMap.ker C.vecMulLinear := by
    intro w hw
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hw ⊢
    have := h w 0 (by simpa using hw)
    simpa using this
  obtain ⟨C₀, hC₀⟩ := factor_through Y.vecMulLinear C.vecMulLinear hker
  let L' : rowSpace Y →ₗ[ℝ] (p → ℝ) := C₀.comp (rowSpace Y).subtype
  have hL' : ∀ w : m → ℝ, L' ⟨Matrix.vecMul w Y, w, rfl⟩ = Matrix.vecMul w C := fun w =>
    LinearMap.congr_fun hC₀ w
  have hmem : ∀ r : rowSpace Y, L' r ∈ rowSpace C := by
    intro r
    obtain ⟨w, hw⟩ := r.2
    have h1 : L' r = Matrix.vecMul w C :=
      (congrArg L' (Subtype.ext hw.symm)).trans (hL' w)
    rw [h1]
    exact ⟨w, rfl⟩
  let L : rowSpace Y →ₗ[ℝ] rowSpace C := LinearMap.codRestrict (rowSpace C) L' hmem
  have hL : ∀ w : m → ℝ, ((L ⟨Matrix.vecMul w Y, w, rfl⟩ : rowSpace C) : p → ℝ) =
      Matrix.vecMul w C := hL'
  refine ⟨L, hL, ?_, ?_⟩
  · intro L2 hL2
    refine LinearMap.ext fun r => ?_
    obtain ⟨v, w, rfl⟩ := r
    exact Subtype.ext ((hL2 w).trans (hL w).symm)
  · intro A hA
    refine ⟨rowSpace_mul_unit Y hA, rowSpace_mul_unit C hA, fun w hw => ?_⟩
    have e : (⟨Matrix.vecMul w (A * Y), hw⟩ : rowSpace Y) =
        ⟨Matrix.vecMul (Matrix.vecMul w A) Y, Matrix.vecMul w A, rfl⟩ :=
      Subtype.ext (Matrix.vecMul_vecMul w A Y).symm
    rw [e, hL, Matrix.vecMul_vecMul]

end Rows

end

end LTIntRelease.LTInt.Ch4
