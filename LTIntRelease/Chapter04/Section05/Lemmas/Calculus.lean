/- Auxiliary lemmas for the proofs of Section 4.5 of the paper (Theorem 401, items 3, 7, 8: the
chain rule, the limit of the finite sensitivity, the bound for Lipschitz derivatives). They are not
statements of the paper; the statements are in `Section05.lean`. -/
import LTIntRelease.Chapter04.Section05.Lemmas.Sensitivity

namespace LTIntRelease.LTInt.Ch4
open Finset Filter Topology
open scoped Matrix
noncomputable section

/-! ### Matrices as linear maps of Euclidean spaces -/

section Mcl

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]

theorem mcl_apply (M : Matrix a b ℝ) (u : EuclideanSpace ℝ b) :
    mcl M u = (WithLp.equiv 2 (a → ℝ)).symm (M *ᵥ (WithLp.equiv 2 (b → ℝ) u)) :=
  Matrix.toEuclideanLin_apply M u

theorem mcl_mul {c : Type*} [Fintype c] [DecidableEq c] (M : Matrix a c ℝ) (N : Matrix c b ℝ)
    (u : EuclideanSpace ℝ b) : mcl (M * N) u = mcl M (mcl N u) := by
  rw [mcl_apply, mcl_apply, mcl_apply, Equiv.apply_symm_apply, Matrix.mulVec_mulVec]

theorem mcl_injective {M N : Matrix a b ℝ} (h : ∀ u, mcl M u = mcl N u) : M = N :=
  Matrix.toEuclideanLin.injective (LinearMap.ext h)

end Mcl

section Jacobian

variable {ι o o' : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o] [Fintype o']
  [DecidableEq o']

theorem mcl_jacobian (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o) (x u : EuclideanSpace ℝ ι) :
    mcl (jacobian F x) u = fderiv ℝ F x u := by
  show Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm (fderiv ℝ F x).toLinearMap) u = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The chain rule in matrix form: if `F' (A z + c) = T F z` near `x`, then
`J' A = T J` at the corresponding point. -/
theorem jacobian_chain {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o}
    {F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ o'} (A : Matrix ι ι ℝ)
    (c x : EuclideanSpace ℝ ι) (T : Matrix o' o ℝ) (hF : DifferentiableAt ℝ F x)
    (hF' : DifferentiableAt ℝ F' (mcl A x + c))
    (hev : ∀ᶠ z in 𝓝 x, F' (mcl A z + c) = mcl T (F z)) :
    jacobian F' (mcl A x + c) * A = T * jacobian F x := by
  have h1 : HasFDerivAt (fun z => F' (mcl A z + c))
      ((fderiv ℝ F' (mcl A x + c)).comp (mcl A)) x :=
    HasFDerivAt.comp x hF'.hasFDerivAt ((mcl A).hasFDerivAt.add_const c)
  have h2 : HasFDerivAt (fun z => mcl T (F z)) ((mcl T).comp (fderiv ℝ F x)) x :=
    (mcl T).hasFDerivAt.comp x hF.hasFDerivAt
  have h3 := h1.unique (h2.congr_of_eventuallyEq hev)
  apply mcl_injective
  intro u
  rw [mcl_mul, mcl_mul, mcl_jacobian, mcl_jacobian]
  exact congrArg (fun φ => φ u) h3

end Jacobian

/-! ### The value of the output form -/

section FormSq

variable {o : Type*} [Fintype o] [DecidableEq o]

theorem formSq_smul (G : Matrix o o ℝ) (c : ℝ) (u : EuclideanSpace ℝ o) :
    formSq G (c • u) = c ^ 2 * formSq G u := by
  have h : WithLp.equiv 2 (o → ℝ) (c • u) = c • WithLp.equiv 2 (o → ℝ) u := rfl
  unfold formSq
  rw [h, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem formSq_eq_norm {G : Matrix o o ℝ} (hG : G.PosSemidef) (u : EuclideanSpace ℝ o) :
    formSq G u = ‖mcl hG.sqrt u‖ ^ 2 := by
  unfold formSq
  rw [← sqrt_dot_self hG, mcl_apply, PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

theorem formSq_continuous (G : Matrix o o ℝ) : Continuous (formSq G) := by
  have hp : ∀ i : o, Continuous fun u : EuclideanSpace ℝ o => u i :=
    fun i => (EuclideanSpace.proj i).continuous
  unfold formSq
  show Continuous fun u : EuclideanSpace ℝ o => ∑ i, u i * ∑ j, G i j * u j
  exact continuous_finset_sum _ fun i _ =>
    (hp i).mul (continuous_finset_sum _ fun j _ => continuous_const.mul (hp j))

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n]

theorem formSq_jacobian (G : Matrix o o ℝ) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (x : EuclideanSpace ℝ ι) (X : Matrix ι n ℝ) (f : n → ℝ) :
    formSq G (fderiv ℝ F x (stateDirection X f)) =
      (jacobian F x *ᵥ (X *ᵥ f)) ⬝ᵥ (G *ᵥ (jacobian F x *ᵥ (X *ᵥ f))) := by
  rw [← mcl_jacobian, mcl_apply]
  unfold formSq stateDirection
  simp only [Equiv.apply_symm_apply]

end FormSq

/-! ### Item 7: the limit of the finite sensitivity -/

section Limit

variable {ι o σ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o] [Fintype σ]
  [Fintype n]

theorem finiteSensitivity_tendsto (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o)
    (x : σ → EuclideanSpace ℝ ι) (w : σ → ℝ) (G : σ → Matrix o o ℝ) (X : Matrix ι n ℝ) (f : n → ℝ)
    (hF : ∀ s, DifferentiableAt ℝ F (x s)) :
    Tendsto (finiteSensitivity F x w G X f) (𝓝[≠] 0)
      (𝓝 (∑ s, w s * formSq (G s) (fderiv ℝ F (x s) (stateDirection X f)))) := by
  unfold finiteSensitivity
  refine tendsto_finset_sum _ fun s _ => Tendsto.const_mul _ ?_
  set d := stateDirection X f with hd
  have h1 : HasDerivAt (fun t : ℝ => x s + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (x s)
  have h2 : HasDerivAt (F ∘ fun t : ℝ => x s + t • d) (fderiv ℝ F (x s) d) 0 :=
    (hF s).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h3 : Tendsto (fun t : ℝ => t⁻¹ • (F (x s + t • d) - F (x s))) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ F (x s) d)) := by
    simpa using h2.tendsto_slope_zero
  refine (((formSq_continuous (G s)).tendsto _).comp h3).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp, formSq_smul, inv_pow]
  ring

end Limit

/-! ### Item 8: the Taylor estimate for Lipschitz derivatives -/

section Taylor

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

theorem lipschitz_taylor (F : E → E') (S : E' →L[ℝ] E') (x h : E) (M₀ : NNReal)
    (hdiff : ∀ u ∈ segment ℝ x (x + h), DifferentiableAt ℝ F u)
    (hlip : LipschitzOnWith M₀ (fun u => S.comp (fderiv ℝ F u)) (segment ℝ x (x + h))) :
    ‖S (F (x + h) - F x) - S (fderiv ℝ F x h)‖ ≤ M₀ * ‖h‖ ^ 2 / 2 := by
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • h ∈ segment ℝ x (x + h) := by
    intro τ hτ
    rw [segment_eq_image']
    exact ⟨τ, hτ, by simp⟩
  let φ : ℝ → E' := fun τ => S (F (x + τ • h)) - S (F x) - τ • S (fderiv ℝ F x h)
  let φ' : ℝ → E' := fun τ => S (fderiv ℝ F (x + τ • h) h) - S (fderiv ℝ F x h)
  have hφ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := by
    intro τ hτ
    have hγ : HasDerivAt (fun τ : ℝ => x + τ • h) h τ := by
      simpa using ((hasDerivAt_id τ).smul_const h).const_add x
    have hFγ : HasDerivAt (F ∘ fun τ : ℝ => x + τ • h) (fderiv ℝ F (x + τ • h) h) τ :=
      (hdiff _ (hmem τ hτ)).hasFDerivAt.comp_hasDerivAt τ hγ
    have hS : HasDerivAt (S ∘ F ∘ fun τ : ℝ => x + τ • h) (S (fderiv ℝ F (x + τ • h) h)) τ :=
      S.hasFDerivAt.comp_hasDerivAt τ hFγ
    have := (hS.sub_const (S (F x))).sub ((hasDerivAt_id τ).smul_const (S (fderiv ℝ F x h)))
    simpa [φ, φ'] using this
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖φ' τ‖ ≤ M₀ * ‖h‖ ^ 2 * τ := by
    intro τ hτ
    have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hτ
    have hL := hlip.dist_le_mul _ (hmem τ hτ') _ (hmem 0 ⟨le_rfl, zero_le_one⟩)
    simp only [zero_smul, add_zero, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hτ.1] at hL
    have e : φ' τ = ((S.comp (fderiv ℝ F (x + τ • h)) - S.comp (fderiv ℝ F x)) h) := by
      simp [φ']
    rw [e]
    calc ‖(S.comp (fderiv ℝ F (x + τ • h)) - S.comp (fderiv ℝ F x)) h‖
        ≤ ‖S.comp (fderiv ℝ F (x + τ • h)) - S.comp (fderiv ℝ F x)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₀ * (τ * ‖h‖)) * ‖h‖ := by gcongr
      _ = M₀ * ‖h‖ ^ 2 * τ := by ring
  have hB : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => (M₀ * ‖h‖ ^ 2 / 2) * τ ^ 2)
      (M₀ * ‖h‖ ^ 2 * τ) τ := by
    intro τ
    refine ((hasDerivAt_pow 2 τ).const_mul (M₀ * ‖h‖ ^ 2 / 2)).congr_deriv ?_
    norm_num
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := φ)
    (f' := φ') (B := fun τ : ℝ => (M₀ * ‖h‖ ^ 2 / 2) * τ ^ 2) (B' := fun τ => M₀ * ‖h‖ ^ 2 * τ)
    (fun τ hτ => (hφ τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hφ τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp [φ]) hB hbound (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa [φ, map_sub, mul_comm, mul_assoc, mul_left_comm] using key

end Taylor

section Weighted

variable {σ V : Type*} [Fintype σ] [NormedAddCommGroup V]

theorem sqrt_weighted_diff (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1) (a b : σ → V)
    (ε : ℝ) (h : ∀ s, ‖a s - b s‖ ≤ ε) :
    |Real.sqrt (∑ s, w s * ‖a s‖ ^ 2) - Real.sqrt (∑ s, w s * ‖b s‖ ^ 2)| ≤ ε := by
  have hε : 0 ≤ ε := by
    by_cases hne : Nonempty σ
    · obtain ⟨s⟩ := hne
      exact (norm_nonneg _).trans (h s)
    · rw [not_nonempty_iff] at hne
      simp at hw1
  let P : EuclideanSpace ℝ σ := (WithLp.equiv 2 (σ → ℝ)).symm fun s => Real.sqrt (w s) * ‖a s‖
  let Q : EuclideanSpace ℝ σ := (WithLp.equiv 2 (σ → ℝ)).symm fun s => Real.sqrt (w s) * ‖b s‖
  have hP : ∀ c : σ → V, ‖(WithLp.equiv 2 (σ → ℝ)).symm fun s => Real.sqrt (w s) * ‖c s‖‖ =
      Real.sqrt (∑ s, w s * ‖c s‖ ^ 2) := by
    intro c
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    show ‖Real.sqrt (w s) * ‖c s‖‖ ^ 2 = _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt (hw s)]
  have hPQ : ‖P - Q‖ ≤ ε := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨hε, ?_⟩
    calc ∑ s, ‖(P - Q) s‖ ^ 2 ≤ ∑ s, w s * ε ^ 2 := by
          refine Finset.sum_le_sum fun s _ => ?_
          show ‖Real.sqrt (w s) * ‖a s‖ - Real.sqrt (w s) * ‖b s‖‖ ^ 2 ≤ w s * ε ^ 2
          have h1 : |‖a s‖ - ‖b s‖| ≤ ε := (abs_norm_sub_norm_le _ _).trans (h s)
          have h2 : (‖a s‖ - ‖b s‖) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
          rw [← mul_sub, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw s)]
          exact mul_le_mul_of_nonneg_left h2 (hw s)
      _ = ε ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
  have := abs_norm_sub_norm_le P Q
  rw [show ‖P‖ = _ from hP a, show ‖Q‖ = _ from hP b] at this
  exact this.trans hPQ

end Weighted

section Lipschitz

variable {ι o σ n : Type*} [Fintype ι] [DecidableEq ι] [Fintype o] [DecidableEq o] [Fintype σ]
  [Fintype n]

theorem finiteSensitivity_lipschitz (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (G : σ → Matrix o o ℝ) (hG : ∀ s, (G s).PosSemidef)
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ o) (x : σ → EuclideanSpace ℝ ι) (X : Matrix ι n ℝ)
    (f : n → ℝ) (t : ℝ) (M₀ : NNReal) (ht : t ≠ 0)
    (hdiff : ∀ s, ∀ u ∈ segment ℝ (x s) (x s + t • stateDirection X f), DifferentiableAt ℝ F u)
    (hlip : ∀ s, LipschitzOnWith M₀ (fun u => (mcl (hG s).sqrt).comp (fderiv ℝ F u))
      (segment ℝ (x s) (x s + t • stateDirection X f))) :
    |Real.sqrt (finiteSensitivity F x w G X f t) -
        Real.sqrt (∑ s, w s * formSq (G s) (fderiv ℝ F (x s) (stateDirection X f)))| ≤
      |t| * M₀ * ‖stateDirection X f‖ ^ 2 / 2 := by
  set d := stateDirection X f with hd
  have hab : ∀ s, ‖t⁻¹ • mcl (hG s).sqrt (F (x s + t • d) - F (x s)) -
      mcl (hG s).sqrt (fderiv ℝ F (x s) d)‖ ≤ |t| * M₀ * ‖d‖ ^ 2 / 2 := by
    intro s
    have h1 := lipschitz_taylor F (mcl (hG s).sqrt) (x s) (t • d) M₀ (hdiff s) (hlip s)
    have e : t⁻¹ • mcl (hG s).sqrt (F (x s + t • d) - F (x s)) -
        mcl (hG s).sqrt (fderiv ℝ F (x s) d) =
        t⁻¹ • (mcl (hG s).sqrt (F (x s + t • d) - F (x s)) -
          mcl (hG s).sqrt (fderiv ℝ F (x s) (t • d))) := by
      simp only [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have hta : |t| ≠ 0 := abs_ne_zero.2 ht
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |t|⁻¹ * ‖mcl (hG s).sqrt (F (x s + t • d) - F (x s)) -
          mcl (hG s).sqrt (fderiv ℝ F (x s) (t • d))‖
        ≤ |t|⁻¹ * (M₀ * ‖t • d‖ ^ 2 / 2) := by gcongr
      _ = |t| * M₀ * ‖d‖ ^ 2 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
          field_simp
          ring_nf
          rw [sq_abs]
          ring
  have hsq : finiteSensitivity F x w G X f t =
      ∑ s, w s * ‖t⁻¹ • mcl (hG s).sqrt (F (x s + t • d) - F (x s))‖ ^ 2 := by
    unfold finiteSensitivity
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [formSq_eq_norm (hG s), norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    ring
  have hsq2 : ∑ s, w s * formSq (G s) (fderiv ℝ F (x s) d) =
      ∑ s, w s * ‖mcl (hG s).sqrt (fderiv ℝ F (x s) d)‖ ^ 2 :=
    Finset.sum_congr rfl fun s _ => by rw [formSq_eq_norm (hG s)]
  rw [hsq, hsq2]
  exact sqrt_weighted_diff w hw hw1 _ _ _ hab

end Lipschitz

end
end LTIntRelease.LTInt.Ch4
