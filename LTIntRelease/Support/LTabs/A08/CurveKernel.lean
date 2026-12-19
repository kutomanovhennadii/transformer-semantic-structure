/- Shared formal support for the paper results.
Related numbered paper statements: 21. -/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Definition 8.10 and Proposition 8.11. Observations may have different
codomains. A local curve is represented by its germ at zero. -/
namespace LTIntRelease.LTabs.A08
open Filter Asymptotics Set
open scoped Topology
noncomputable section

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : X → Type*} [∀ x, NormedAddCommGroup (Y x)] [∀ x, NormedSpace ℝ (Y x)]
  (F : ∀ x, E → Y x) (U : Set E) (θ v : E)

def curveNeutral : Prop :=
  ∃ γ : ℝ → E, γ 0 = θ ∧ HasDerivAt γ v 0 ∧ (∀ᶠ t in 𝓝 0, γ t ∈ U) ∧
    ∀ x, (fun t => F x (γ t) - F x θ) =o[𝓝 0] (fun t : ℝ => t)

/- Paper statement 21 (partial). -/
theorem curve_neutral_iff (hU : U ∈ 𝓝 θ) (L : ∀ x, E →L[ℝ] Y x)
    (hF : ∀ x, HasFDerivAt (F x) (L x) θ) :
    curveNeutral F U θ v ↔ ∀ x, L x v = 0 := by
  constructor
  · rintro ⟨γ,rfl,hγ,_,ho⟩ x
    have hd := (hF x).comp_hasDerivAt 0 hγ
    apply hd.unique
    rw [hasDerivAt_iff_isLittleO]
    simpa [Function.comp_def] using ho x
  · intro hv
    let γ := fun t : ℝ => θ + t • v
    have hz : γ 0 = θ := by simp [γ]
    have hd : HasDerivAt γ v 0 := by
      simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add θ)
    refine ⟨γ,hz,hd,hd.continuousAt (hz.symm ▸ hU),?_⟩
    intro x
    have hh : HasFDerivAt (F x) (L x) (γ 0) := hz.symm ▸ hF x
    have ht := hh.comp_hasDerivAt 0 hd
    rw [hv, hasDerivAt_iff_isLittleO] at ht
    simpa [Function.comp_def, hz] using ht

omit [∀ x, NormedSpace ℝ (Y x)] in
/- Paper statement 21 (partial). -/
theorem orbit_curve_neutral {G : Type*} [SMul G E]
    (γ : ℝ → E) (hz : γ 0 = θ) (hd : HasDerivAt γ v 0)
    (hU : ∀ᶠ t in 𝓝 0, γ t ∈ U)
    (horb : ∀ᶠ t in 𝓝 0, ∃ g : G, γ t = g • θ)
    (hinv : ∀ (g : G), g • θ ∈ U → ∀ x, F x (g • θ) = F x θ) :
    curveNeutral F U θ v := by
  refine ⟨γ,hz,hd,hU,?_⟩
  intro x
  have hh : (fun t => F x (γ t) - F x θ) =ᶠ[𝓝 0] (fun _ => (0 : Y x)) := by
    filter_upwards [hU,horb] with t ht ⟨g,hg⟩
    rw [hg] at ht ⊢
    exact sub_eq_zero.mpr (hinv g ht x)
  exact (isLittleO_zero _ _).congr' hh.symm EventuallyEq.rfl

end
end LTIntRelease.LTabs.A08
