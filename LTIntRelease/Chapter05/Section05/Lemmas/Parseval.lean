/- Auxiliary lemmas for Section 5.5 of the paper: the operators of tables (Definition 492) and their Parseval identities. -/
import LTIntRelease.Chapter05.Section05.Lemmas.Projectors

namespace LTIntRelease.LTInt.Ch5
open scoped InnerProductSpace
open Finset
noncomputable section

/-! ### Parseval identities for the operators `K_T` (Lemma 493 is the finite sum below) -/

section Parseval
variable {X C : Type*} [Fintype X] [Fintype C] (μ : FinWeight X) (ν : FinWeight C)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_tab_slice (T T' : WL2 (μ.prod ν) V) :
    ⟪T, T'⟫_ℝ = ∑ c, ν.mass c * ⟪slice μ ν T c, slice μ ν T' c⟫_ℝ := by
  rw [WL2.inner_def T T', Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [WL2.inner_def (slice μ ν T c) (slice μ ν T' c), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  show μ.mass x * ν.mass c * ⟪T (x, c), T' (x, c)⟫_ℝ =
    ν.mass c * (μ.mass x * ⟪T (x, c), T' (x, c)⟫_ℝ)
  ring

theorem tabOpRaw_apply (T : WL2 (μ.prod ν) V) (f : WL2 μ ℝ) (c : C) :
    tabOpRaw μ ν T f c = ∑ y, (μ.mass y * f y) • centerC μ ν T (y, c) := by
  show (∑ y, (μ.mass y * f y) • T (y, c)) -
    ∑ c', ν.mass c' • ∑ y, (μ.mass y * f y) • T (y, c') = _
  simp only [centerC_apply, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c' _ => smul_comm _ _ _

theorem tabOpRaw_sub (T T' : WL2 (μ.prod ν) V) (f : WL2 μ ℝ) :
    tabOpRaw μ ν (T - T') f = tabOpRaw μ ν T f - tabOpRaw μ ν T' f := by
  refine WL2.ext (fun c => ?_)
  show tabOpRaw μ ν (T - T') f c = tabOpRaw μ ν T f c - tabOpRaw μ ν T' f c
  simp only [tabOpRaw_apply, map_sub, WL2.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem Qop_inner (U : Submodule ℝ (WL2 μ ℝ)) (T T' : WL2 (μ.prod ν) V) :
    ⟪Qop μ ν U T, Qop μ ν U T'⟫_ℝ =
      ∑ k, ⟪tabOpRaw μ ν T (bU μ U k), tabOpRaw μ ν T' (bU μ U k)⟫_ℝ := by
  rw [inner_tab_slice μ ν]
  have h : ∀ c, ⟪slice μ ν (Qop μ ν U T) c, slice μ ν (Qop μ ν U T') c⟫_ℝ =
      ∑ k, ⟪tabOpRaw μ ν T (bU μ U k) c, tabOpRaw μ ν T' (bU μ U k) c⟫_ℝ := by
    intro c
    have e1 : slice μ ν (Qop μ ν U T) c = projU μ U (slice μ ν (centerC μ ν T) c) := rfl
    have e2 : slice μ ν (Qop μ ν U T') c = projU μ U (slice μ ν (centerC μ ν T') c) := rfl
    have e3 : ∀ (g g' : WL2 μ V), ⟪projU μ U g, projU μ U g'⟫_ℝ = ⟪projU μ U g, g'⟫_ℝ := by
      intro g g'
      rw [inner_projU_comm μ U g (projU μ U g'), projU_idem, ← inner_projU_comm]
    rw [e1, e2, e3, inner_projU]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [tabOpRaw_apply μ ν T, tabOpRaw_apply μ ν T']
    rfl
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rfl

theorem Qop_norm_sq (U : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) V) :
    ‖Qop μ ν U T‖ ^ 2 = ∑ k, ‖tabOpRaw μ ν T (bU μ U k)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Qop_inner]
  exact Finset.sum_congr rfl (fun k _ => real_inner_self_eq_norm_sq _)

theorem norm_tabOpRaw_le (U : Submodule ℝ (WL2 μ ℝ)) (T : WL2 (μ.prod ν) V) (f : U) :
    ‖tabOpRaw μ ν T (f : WL2 μ ℝ)‖ ≤ ‖f‖ * ‖Qop μ ν U T‖ := by
  set b := stdOrthonormalBasis ℝ U with hb
  have hf : (f : WL2 μ ℝ) = ∑ k, ⟪b k, f⟫_ℝ • bU μ U k := by
    have := congrArg (fun v : U => (v : WL2 μ ℝ)) (b.sum_repr' f)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have hK : tabOpRaw μ ν T (f : WL2 μ ℝ) =
      ∑ k, ⟪b k, f⟫_ℝ • tabOpRaw μ ν T (bU μ U k) := by
    rw [hf, map_sum]
    exact Finset.sum_congr rfl (fun k _ => map_smul _ _ _)
  have h1 : ‖tabOpRaw μ ν T (f : WL2 μ ℝ)‖ ≤
      ∑ k, |⟪b k, f⟫_ℝ| * ‖tabOpRaw μ ν T (bU μ U k)‖ := by
    rw [hK]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    exact le_of_eq (by rw [norm_smul, Real.norm_eq_abs])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |⟪b k, f⟫_ℝ|)
    (fun k => ‖tabOpRaw μ ν T (bU μ U k)‖)
  beta_reduce at h2
  have h3 : ∑ k, |⟪b k, f⟫_ℝ| ^ 2 = ‖f‖ ^ 2 := by
    have h := b.repr.norm_map f
    have h' : ‖b.repr f‖ ^ 2 = ‖f‖ ^ 2 := by rw [h]
    rw [PiLp.norm_sq_eq_of_L2] at h'
    simpa [OrthonormalBasis.repr_apply_apply] using h'
  rw [h3, ← Qop_norm_sq μ ν U T] at h2
  refine h1.trans (le_of_sq_le_sq_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_)
  rw [mul_pow]
  exact h2

end Parseval

end
end LTIntRelease.LTInt.Ch5
