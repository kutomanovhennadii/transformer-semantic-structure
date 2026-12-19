/- Shared formal support for the paper results.
Related numbered paper statements: 21. -/
import LTIntRelease.Support.LTabs.A08.Fiber

namespace LTIntRelease.LTabs.A08
open Filter
open scoped Topology
section Derivatives
variable {P Z ι : Type*} {Y : ι → Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/- Paper statement 21 (partial). -/
theorem curve_tangent_neutral (f : ∀ i, P → Y i)
    (D : ∀ i, P →L[ℝ] Y i) (p : P) (γ : ℝ → P) (V : ℝ →L[ℝ] P)
    (hp : γ 0 = p) (hf : ∀ i, HasFDerivAt (f i) (D i) p)
    (hγ : HasFDerivAt γ V 0)
    (hconst : ∀ i, ∀ᶠ t in nhds (0:ℝ), f i (γ t) = f i p) :
    ∀ i, D i (V 1) = 0 := by
  intro i
  have hfi : HasFDerivAt (f i) (D i) (γ 0) := by rw [hp]; exact hf i
  have hc := hfi.comp 0 hγ
  have hz : HasFDerivAt (fun t => f i (γ t)) (0 : ℝ →L[ℝ] Y i) 0 :=
    (hasFDerivAt_const (f i p) (0:ℝ)).congr_of_eventuallyEq (hconst i)
  have he := hc.unique hz
  exact congrArg (fun L : ℝ →L[ℝ] Y i => L 1) he

theorem derivative_factor (I : P → Z) (Ψ : ∀ i, Z → Y i) (p : P)
    (J : P →L[ℝ] Z) (D : ∀ i, Z →L[ℝ] Y i)
    (hI : HasFDerivAt I J p) (hΨ : ∀ i, HasFDerivAt (Ψ i) (D i) (I p)) :
    ∀ i, HasFDerivAt (Ψ i ∘ I) ((D i).comp J) p :=
  fun i => (hΨ i).comp p hI

theorem derivative_factor_kernel (I : P → Z) (Ψ : ∀ i, Z → Y i) (p : P)
    (J : P →L[ℝ] Z) (D : ∀ i, Z →L[ℝ] Y i)
    (hI : HasFDerivAt I J p) (hΨ : ∀ i, HasFDerivAt (Ψ i) (D i) (I p))
    (L : Submodule ℝ P) (hL : L ≤ LinearMap.ker J.toLinearMap) :
    jointKernel (fun i => (fderiv ℝ (Ψ i ∘ I) p).toLinearMap) = L ↔
      LinearMap.ker J.toLinearMap = L ∧
        LinearMap.range J.toLinearMap ⊓ jointKernel (fun i => (D i).toLinearMap) = ⊥ := by
  have he : (fun i => (fderiv ℝ (Ψ i ∘ I) p).toLinearMap) =
      (fun i => (D i).toLinearMap.comp J.toLinearMap) := by
    funext i
    rw [(derivative_factor I Ψ p J D hI hΨ i).fderiv]
    rfl
  rw [he]
  exact kernel_orbit_iff J.toLinearMap (fun i => (D i).toLinearMap) L hL

end Derivatives
end LTIntRelease.LTabs.A08
