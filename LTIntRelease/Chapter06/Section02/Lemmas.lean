/- Lemmas for Section 6.2 of the paper. -/
import LTIntRelease.Chapter06.Section02.Definitions
import LTIntRelease.Chapter06.Section01

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter
noncomputable section

section Matrices
variable {I J : Type*} [Fintype I] [Fintype J]

theorem euclid_inner {K : Type*} [Fintype K] (x y : EuclideanSpace ℝ K) :
    ⟪x, y⟫_ℝ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem act_apply (A : EuclideanSpace ℝ (I × J)) (a : EuclideanSpace ℝ J) (i : I) :
    act A a i = ∑ j, A (i, j) * a j := rfl

theorem outer_inner (x : EuclideanSpace ℝ I) (a : EuclideanSpace ℝ J) (N : EuclideanSpace ℝ (I × J)) :
    ⟪outer x a, N⟫_ℝ = ⟪x, act N a⟫_ℝ := by
  rw [euclid_inner, euclid_inner, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show x i * a j * N (i, j) = _
  ring

theorem actT_inner (A : EuclideanSpace ℝ (I × J)) (x : EuclideanSpace ℝ I) (a : EuclideanSpace ℝ J) :
    ⟪actT A x, a⟫_ℝ = ⟪x, act A a⟫_ℝ := by
  rw [euclid_inner, euclid_inner]
  simp only [act_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (∑ i, A (i, j) * x i) * a j = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `A ↦ A a` as a linear operator. -/
def actL (a : EuclideanSpace ℝ J) : EuclideanSpace ℝ (I × J) →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => act A a
      map_add' := fun A B => by
        ext i
        show ∑ j, (A (i, j) + B (i, j)) * a j = ∑ j, A (i, j) * a j + ∑ j, B (i, j) * a j
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
      map_smul' := fun r A => by
        ext i
        show ∑ j, r * A (i, j) * a j = r * ∑ j, A (i, j) * a j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _ }

/-- `a ↦ A a` as a linear operator. -/
def actR (A : EuclideanSpace ℝ (I × J)) : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => act A a
      map_add' := fun a b => by
        ext i
        show ∑ j, A (i, j) * (a j + b j) = ∑ j, A (i, j) * a j + ∑ j, A (i, j) * b j
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
      map_smul' := fun r a => by
        ext i
        show ∑ j, A (i, j) * (r * a j) = r * ∑ j, A (i, j) * a j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }

theorem actL_apply (a : EuclideanSpace ℝ J) (A : EuclideanSpace ℝ (I × J)) : actL a A = act A a := rfl

theorem act_zero (a : EuclideanSpace ℝ J) : act (0 : EuclideanSpace ℝ (I × J)) a = 0 := by
  rw [← actL_apply, map_zero]

end Matrices

namespace Element
variable {Ξ Word : Type*} [Fintype Ξ] [Fintype Word] {c : Corpus Ξ Word} {V W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U I J : Type*} [Fintype I] [Fintype J] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e : Element c V W U I J H)

theorem table_zero (ϑ : V) (ω : W) : e.table ϑ 0 ω = e.b ϑ := by
  funext ξ
  rw [table, act_zero, add_zero]

theorem risk_zero (ϑ : V) (ω : W) : e.risk ϑ 0 ω = (e.rest ϑ).risk (e.b ϑ) := by
  rw [risk, table_zero]

variable [CompleteSpace H] [DecidableEq Ξ]

theorem δ_zero (ϑ : V) (ω : W) (ξ : Ξ) : e.δ ϑ 0 ω ξ = e.δ₀ ϑ ξ := by rw [δ, table_zero, δ₀]

theorem g_zero (ϑ : V) (ω : W) (ξ : Ξ) : e.g ϑ 0 ω ξ = (e.rest ϑ).undertraining (e.b ϑ) ξ := by
  rw [g, table_zero]

/-- The gradient of the risk with respect to the output matrix. -/
theorem hasGradientAt_matrix {ϑ : V} {A : EuclideanSpace ℝ (I × J)} {ω : W} (hr : e.Regular ϑ A ω) :
    HasGradientAt (fun A => e.risk ϑ A ω) (∑ ξ, outer (e.δ ϑ A ω ξ) (e.a ω (e.u ϑ ξ))) A := by
  have h1 : HasFDerivAt (fun A => e.table ϑ A ω)
      (ContinuousLinearMap.pi fun ξ => actL (e.a ω (e.u ϑ ξ))) A :=
    hasFDerivAt_pi.2 fun ξ => ((actL (e.a ω (e.u ϑ ξ))).hasFDerivAt).const_add (e.b ϑ ξ)
  have h2 := ((e.rest ϑ).risk_differentiableAt hr).hasFDerivAt.comp A h1
  refine hasGradientAt_of_inner h2 fun N => ?_
  rw [ContinuousLinearMap.comp_apply, (e.rest ϑ).risk_fderiv hr, sum_inner]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [outer_inner]
  rfl

/-- The gradient of the risk with respect to the setting. -/
theorem hasGradientAt_setting [CompleteSpace W] {ϑ : V} {A : EuclideanSpace ℝ (I × J)} {ω : W}
    (hω : ω ∈ e.Ω) (hr : e.Regular ϑ A ω) :
    HasGradientAt (fun ω => e.risk ϑ A ω)
      (∑ ξ, ContinuousLinearMap.adjoint (fderiv ℝ (fun ω => e.a ω (e.u ϑ ξ)) ω)
        (actT A (e.δ ϑ A ω ξ))) ω := by
  have h0 : ∀ ξ, HasFDerivAt (fun ω => e.a ω (e.u ϑ ξ)) (fderiv ℝ (fun ω => e.a ω (e.u ϑ ξ)) ω) ω :=
    fun ξ => (((e.a_smooth (e.u ϑ ξ)).contDiffAt (e.Ω_open.mem_nhds hω)).differentiableAt
      le_rfl).hasFDerivAt
  have h1 : HasFDerivAt (fun ω => e.table ϑ A ω)
      (ContinuousLinearMap.pi fun ξ => (actR A).comp (fderiv ℝ (fun ω => e.a ω (e.u ϑ ξ)) ω)) ω :=
    hasFDerivAt_pi.2 fun ξ => ((actR A).hasFDerivAt.comp ω (h0 ξ)).const_add (e.b ϑ ξ)
  have h2 := ((e.rest ϑ).risk_differentiableAt hr).hasFDerivAt.comp ω h1
  refine hasGradientAt_of_inner h2 fun d => ?_
  rw [ContinuousLinearMap.comp_apply, (e.rest ϑ).risk_fderiv hr, sum_inner]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, actT_inner]
  rfl

theorem regular_zero {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) (ω : W) :
    e.Regular ϑ 0 ω := by
  intro ξ
  rw [table_zero]
  exact h ξ

theorem hasGradientAt_off {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) (ω : W) :
    HasGradientAt (fun A => e.risk ϑ A ω) (e.M ϑ ω) 0 := by
  have h1 := e.hasGradientAt_matrix (e.regular_zero h ω)
  simp only [δ_zero] at h1
  exact h1

/-- The coordinate `(i, j)` of the matrix `M_e(ω)` as a sum over the attained inputs. -/
theorem M_apply (ϑ : V) (ω : W) (i : I) (j : J) :
    e.M ϑ ω (i, j) = ∑ ξ, e.δ₀ ϑ ξ i * e.a ω (e.u ϑ ξ) j := by
  have h : e.M ϑ ω (i, j) = (EuclideanSpace.proj (i, j) : EuclideanSpace ℝ (I × J) →L[ℝ] ℝ)
      (∑ ξ, outer (e.δ₀ ϑ ξ) (e.a ω (e.u ϑ ξ))) := rfl
  rw [h, map_sum]
  rfl

open Classical in
theorem M_apply_inputs (ϑ : V) (ω : W) (i : I) (j : J) :
    e.M ϑ ω (i, j) = ∑ x : e.inputs ϑ, e.G ϑ 0 ω x.1 i * e.a ω x.1 j := by
  rw [M_apply, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := e.inputs ϑ) (g := e.u ϑ)
    (fun ξ _ => Finset.mem_image_of_mem _ (Finset.mem_univ ξ)), ← Finset.sum_coe_sort (e.inputs ϑ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : e.G ϑ 0 ω x.1 i = ∑ ξ ∈ univ.filter (fun ξ => e.u ϑ ξ = x.1), e.δ₀ ϑ ξ i := by
    have h1 : e.G ϑ 0 ω x.1 i = (EuclideanSpace.proj i : EuclideanSpace ℝ I →L[ℝ] ℝ)
        (∑ ξ ∈ univ.filter (fun ξ => e.u ϑ ξ = x.1), e.δ ϑ 0 ω ξ) := rfl
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun ξ _ => by rw [δ_zero]; rfl
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [(Finset.mem_filter.1 hξ).2]

/-- A functional on a finite set of inputs that vanishes on a spanning family is zero. -/
theorem zero_of_span {X κ : Type*} [Fintype X] {f : κ → X → ℝ}
    (hs : Submodule.span ℝ (Set.range f) = ⊤) {γ : X → ℝ} (h : ∀ k, ∑ x, γ x * f k x = 0) (x : X) :
    γ x = 0 := by
  classical
  let φ : (X → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ x, γ x * v x
      map_add' := fun v w => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _ }
  have h1 : φ = 0 := LinearMap.ext_on_range hs fun k => by
    rw [LinearMap.zero_apply]
    exact h k
  have h2 : φ (Pi.single x 1) = γ x := by
    show ∑ y, γ y * (Pi.single x (1 : ℝ) : X → ℝ) y = γ x
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, mul_zero])
      (fun hx => absurd (Finset.mem_univ x) hx), Pi.single_eq_same, mul_one]
  rw [← h2, h1, LinearMap.zero_apply]

/-- The path of Lemma 575: the setting `ω` and the output matrix `-t M / ‖M‖`. -/
def path (ϑ : V) (ω : W) (t : ℝ) : ℝ := e.risk ϑ (-(t / ‖e.M ϑ ω‖) • e.M ϑ ω) ω

theorem path_zero (ϑ : V) (ω : W) : e.path ϑ ω 0 = (e.rest ϑ).risk (e.b ϑ) := by
  rw [path, zero_div, neg_zero, zero_smul, risk_zero]

theorem path_deriv {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) {ω : W}
    (hM : e.M ϑ ω ≠ 0) : HasDerivAt (e.path ϑ ω) (-‖e.M ϑ ω‖) 0 := by
  have hn : ‖e.M ϑ ω‖ ≠ 0 := norm_ne_zero_iff.2 hM
  have h1 : HasDerivAt (fun t : ℝ => -(t / ‖e.M ϑ ω‖) • e.M ϑ ω) (-(1 / ‖e.M ϑ ω‖) • e.M ϑ ω) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const _).neg).smul_const _
  have h2 : HasFDerivAt (fun A => e.risk ϑ A ω)
      (InnerProductSpace.toDual ℝ _ (e.M ϑ ω)) (-((0 : ℝ) / ‖e.M ϑ ω‖) • e.M ϑ ω) := by
    rw [zero_div, neg_zero, zero_smul]
    exact (e.hasGradientAt_off h ω).hasFDerivAt
  refine (h2.comp_hasDerivAt (0 : ℝ) h1).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- A switched-off element that sees undertraining admits a decrease of the risk. -/
theorem improves {ϑ : V} (h : ∀ ξ, DifferentiableAt ℝ ((e.rest ϑ).Φ ξ) (e.b ϑ)) {ω : W}
    (hM : e.M ϑ ω ≠ 0) : ∃ A, e.risk ϑ A ω < (e.rest ϑ).risk (e.b ϑ) := by
  by_contra hc
  push_neg at hc
  have h1 : IsLocalMin (e.path ϑ ω) 0 := Filter.Eventually.of_forall fun t => by
    rw [path_zero]
    exact hc _
  have h2 := h1.hasDerivAt_eq_zero (e.path_deriv h hM)
  exact hM (norm_eq_zero.1 (neg_eq_zero.1 h2))

end Element

end
end LTIntRelease.LTInt.Ch6
