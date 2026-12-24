/- Helper lemmas of Section 1.4 for Theorems 56, 57 and 59 and Proposition 58. -/
import LTIntRelease.Chapter01.Section04.Definitions
import LTIntRelease.Support.LTabs.A04.Differential

namespace LTIntRelease.LTInt.Ch1
open Set Filter
open scoped BigOperators Topology
noncomputable section

/-! ### Theorem 56: finite difference of aggregates -/

section Aggregates
variable {I : Type*} {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem sum_extend {J K : Finset I} (hJK : J ⊆ K) (a : I → ℝ) (v : I → F)
    (ha0 : ∀ j ∉ J, a j = 0) : ∑ j ∈ J, a j • v j = ∑ j ∈ K, a j • v j :=
  Finset.sum_subset hJK fun j _ hj => by simp [ha0 j hj]

theorem sum_extend_real {J K : Finset I} (hJK : J ⊆ K) (a : I → ℝ)
    (ha0 : ∀ j ∉ J, a j = 0) : ∑ j ∈ J, a j = ∑ j ∈ K, a j :=
  Finset.sum_subset hJK fun j _ hj => ha0 j hj

theorem aggregate_terms1 (a a' : ℝ) (v v' : F) :
    a' • v' - a • v = a • (v' - v) + (a' - a) • v + (a' - a) • (v' - v) := by
  simp only [smul_sub, sub_smul]
  abel

theorem aggregate_terms2 (a a' : ℝ) (v v' : F) :
    a' • v' - a • v = a' • (v' - v) + (a' - a) • v := by
  simp only [smul_sub, sub_smul]
  abel

theorem aggregate_terms3 (a a' : ℝ) (v v' : F) :
    a' • v' - a • v = a • (v' - v) + (a' - a) • v' := by
  simp only [smul_sub, sub_smul]
  abel

end Aggregates

/-! ### Theorem 57: total differential of attention -/

section Attention
open LTIntRelease.LTabs.A04
variable {I : Type*} [DecidableEq I] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_log_eq (w : E → ℝ) (x : E) (hd : DifferentiableAt ℝ w x) (hp : w x ≠ 0)
    (ξ : E) : fderiv ℝ (fun y => Real.log (w y)) x ξ = fderiv ℝ w x ξ / w x := by
  rw [(hd.hasFDerivAt.log hp).fderiv]
  simp [div_eq_inv_mul]

theorem aggregate_contDiffOn (J : Finset I) (hJ : J.Nonempty) (U : Set E)
    (w : I → E → ℝ) (v : I → E → F) (hw : ∀ j ∈ J, ContDiffOn ℝ 1 (w j) U)
    (hpos : ∀ j ∈ J, ∀ x ∈ U, 0 < w j x) (hv : ∀ j ∈ J, ContDiffOn ℝ 1 (v j) U) :
    ContDiffOn ℝ 1 (fun y => ∑ j ∈ J, (w j y / ∑ k ∈ J, w k y) • v j y) U := by
  refine ContDiffOn.sum fun j hj => ?_
  refine ContDiffOn.smul ?_ (hv j hj)
  exact (hw j hj).div (ContDiffOn.sum fun k hk => hw k hk)
    (fun y hy => (Finset.sum_pos (fun k hk => hpos k hk y hy) hJ).ne')

/-- The total derivative of the normalized weighted sum, in the centered form. -/
theorem aggregate_fderiv (J : Finset I) (hJ : J.Nonempty) (U : Set E) (hU : IsOpen U)
    (w : I → E → ℝ) (v : I → E → F) (hw : ∀ j ∈ J, ContDiffOn ℝ 1 (w j) U)
    (hpos : ∀ j ∈ J, ∀ x ∈ U, 0 < w j x) (hv : ∀ j ∈ J, ContDiffOn ℝ 1 (v j) U)
    (Z : E → F) (hZ : ∀ x ∈ U, Z x = ∑ j ∈ J, (w j x / ∑ k ∈ J, w k x) • v j x)
    (x : E) (hx : x ∈ U) (ξ : E) :
    fderiv ℝ Z x ξ =
      ∑ j ∈ J, (w j x / ∑ k ∈ J, w k x) • fderiv ℝ (v j) x ξ +
      ∑ j ∈ J, ((w j x / ∑ k ∈ J, w k x) * fderiv ℝ (fun y => Real.log (w j y)) x ξ) •
        (v j x - Z x) := by
  have hwd : ∀ j ∈ J, DifferentiableAt ℝ (w j) x := fun j hj =>
    ((hw j hj).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hvd : ∀ j ∈ J, DifferentiableAt ℝ (v j) x := fun j hj =>
    ((hv j hj).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hk := kernel_hasFDerivAt J hJ w v (fun j => fderiv ℝ (w j) x)
    (fun j => fderiv ℝ (v j) x) x (fun j hj => hpos j hj x hx)
    (fun j hj => (hwd j hj).hasFDerivAt) (fun j hj => (hvd j hj).hasFDerivAt)
  have hev : Z =ᶠ[𝓝 x] (fun y => kernel J (fun j => w j y) (fun j => v j y)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => hZ y hy
  rw [(hk.congr_of_eventuallyEq hev).fderiv, outputCLM_centered]
  have hZx : Z x = ∑ j ∈ J, (w j x / ∑ k ∈ J, w k x) • v j x := hZ x hx
  simp only [LTIntRelease.LTabs.A04.avg, LTIntRelease.LTabs.A04.weight,
    LTIntRelease.LTabs.A04.mass]
  rw [hZx]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [fderiv_log_eq (w j) x (hwd j hj) (hpos j hj x hx).ne', smul_smul]
  simp [weight, mass, div_eq_inv_mul, mul_comm, mul_left_comm]

end Attention

/-! ### Proposition 58: the projection -/

section Projection
variable {H : Type*} [Fintype H] [DecidableEq H] {F : H → Type*}
  [∀ h, NormedAddCommGroup (F h)] [∀ h, NormedSpace ℝ (F h)]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem projection_norm_le (O : (∀ h, F h) →L[ℝ] Y) (z : ∀ h, F h) :
    ‖O z‖ ≤ ∑ h, ‖O.comp (ContinuousLinearMap.single ℝ F h)‖ * ‖z h‖ := by
  have hz : z = ∑ h, Pi.single h (z h) := (Finset.univ_sum_single z).symm
  calc ‖O z‖ = ‖∑ h, O (Pi.single h (z h))‖ := by
        conv_lhs => rw [hz]
        rw [map_sum]
    _ ≤ ∑ h, ‖O (Pi.single h (z h))‖ := norm_sum_le _ _
    _ ≤ ∑ h, ‖O.comp (ContinuousLinearMap.single ℝ F h)‖ * ‖z h‖ :=
        Finset.sum_le_sum fun h _ => (O.comp (ContinuousLinearMap.single ℝ F h)).le_opNorm (z h)

end Projection

/-! ### Theorem 59: sharing -/

section Sharing
variable {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G] {P : G → Type*}
  [∀ p, NormedAddCommGroup (P p)] [∀ p, NormedSpace ℝ (P p)]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

theorem cShare_apply (g : H → G) (θ : ∀ p, P p) (r : R) :
    cShare g (θ, r) = (fun h => θ (g h), r) := rfl

theorem single_clm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → Type*}
    [∀ i, NormedAddCommGroup (φ i)] [∀ i, NormedSpace ℝ (φ i)] (i : ι) (x : φ i) :
    ContinuousLinearMap.single ℝ φ i x = Pi.single i x := rfl

theorem cShare_single (g : H → G) (p : G) (ξ : P p) :
    cShare g (ContinuousLinearMap.single ℝ P p ξ, (0 : R)) =
      (∑ h : {h : H // g h = p},
        ContinuousLinearMap.single ℝ (fun h => P (g h)) h.val (copyAt g ξ h), (0 : R)) := by
  refine Prod.ext ?_ rfl
  funext h'
  rw [cShare_apply]
  show (ContinuousLinearMap.single ℝ P p ξ) (g h') =
    (∑ h : {h : H // g h = p},
      ContinuousLinearMap.single ℝ (fun h => P (g h)) h.val (copyAt g ξ h)) h'
  rw [Finset.sum_apply]
  simp only [single_clm_apply]
  by_cases hp : g h' = p
  · subst hp
    rw [Finset.sum_eq_single (⟨h', rfl⟩ : {h : H // g h = g h'})]
    · simp [copyAt]
    · intro h _ hne
      have : h' ≠ h.val := fun e => hne (Subtype.ext e.symm)
      exact Pi.single_eq_of_ne this _
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Pi.single_eq_of_ne hp]
    symm
    refine Finset.sum_eq_zero fun h _ => ?_
    have : h' ≠ h.val := fun e => hp (e ▸ h.property)
    exact Pi.single_eq_of_ne this _

end Sharing

end
end LTIntRelease.LTInt.Ch1
