/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A08.Fiber

namespace LTIntRelease.LTabs.A08
section Factorization
variable {E K F : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup K] [Module ℝ K]
  [AddCommGroup F] [Module ℝ F]

theorem differential_factorization (X U : K →ₗ[ℝ] F) (Y V : E →ₗ[ℝ] K)
    (hx : Function.Injective X) (hy : Function.Surjective Y)
    (h : U.comp Y + X.comp V = 0) :
    ∃! G : K →ₗ[ℝ] K, U = X.comp G ∧ V = -(G.comp Y) := by
  have he : ∀ z, U (Y z) + X (V z) = 0 := by
    intro z
    exact congrArg (fun L : E →ₗ[ℝ] F => L z) h
  have hr : ∀ k, U k ∈ LinearMap.range X := by
    intro k
    obtain ⟨z, rfl⟩ := hy k
    refine ⟨-V z, ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (he z)).symm
  let G := (LinearEquiv.ofInjective X hx).symm.toLinearMap.comp (U.codRestrict (LinearMap.range X) hr)
  have hG : ∀ k, X (G k) = U k := by
    intro k
    exact congrArg Subtype.val ((LinearEquiv.ofInjective X hx).apply_symm_apply ⟨U k, hr k⟩)
  have hU : U = X.comp G := by ext k; exact (hG k).symm
  have hV : V = -(G.comp Y) := by
    ext z
    apply hx
    change X (V z) = X (-G (Y z))
    rw [map_neg, hG]
    exact eq_neg_of_add_eq_zero_right (he z)
  refine ⟨G, ⟨hU, hV⟩, ?_⟩
  intro H hH
  ext k
  apply hx
  rw [hG]
  exact (congrArg (fun L : K →ₗ[ℝ] F => L k) hH.1).symm

theorem differential_factorization_converse (X : K →ₗ[ℝ] F) (Y : E →ₗ[ℝ] K)
    (G : K →ₗ[ℝ] K) :
    (X.comp G).comp Y + X.comp (-(G.comp Y)) = 0 := by
  ext z
  simp

theorem differential_two_actions (X U : K →ₗ[ℝ] F) (Y V : E →ₗ[ℝ] K)
    (R : K ≃ₗ[ℝ] K) (hx : Function.Injective X) (hy : Function.Surjective Y)
    (h0 : U.comp Y + X.comp V = 0)
    (h1 : U.comp (R.toLinearMap.comp Y) + X.comp (R.toLinearMap.comp V) = 0) :
    ∃! G : K →ₗ[ℝ] K, U = X.comp G ∧ V = -(G.comp Y) ∧
      G.comp R.toLinearMap = R.toLinearMap.comp G := by
  obtain ⟨G, ⟨hu,hv⟩, huniq⟩ := differential_factorization X U Y V hx hy h0
  have hc : G.comp R.toLinearMap = R.toLinearMap.comp G := by
    ext k
    obtain ⟨z, rfl⟩ := hy k
    have he := congrArg (fun L : E →ₗ[ℝ] F => L z) h1
    rw [hu, hv] at he
    change X (G (R (Y z))) + X (R (-(G (Y z)))) = 0 at he
    rw [map_neg, map_neg] at he
    exact hx (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using he))
  exact ⟨G, ⟨hu,hv,hc⟩, fun H hH => huniq H ⟨hH.1,hH.2.1⟩⟩

end Factorization
end LTIntRelease.LTabs.A08
