/- Formation and reuse of semantic structures.
Related numbered paper statements: 348, 385, 463, 464, 465. -/
import LTIntRelease.Chapter06.Core.LegacyTwoReadouts

import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace LTIntRelease.LTInt.P05

open MeasureTheory Set Filter LTIntRelease.Literature.ModernCausal.DenseHeads

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive SemanticFormula (U : Set E) : (E → ℝ) → Prop where
  | param (L : E →L[ℝ] ℝ) : SemanticFormula U (fun x => L x)
  | fixed (a : ℝ) : SemanticFormula U (fun _ => a)
  | add {f g} : SemanticFormula U f → SemanticFormula U g →
      SemanticFormula U (fun x => f x + g x)
  | mul {f g} : SemanticFormula U f → SemanticFormula U g →
      SemanticFormula U (fun x => f x * g x)
  | exp {f} : SemanticFormula U f → SemanticFormula U (fun x => Real.exp (f x))
  | divide {f g} : SemanticFormula U f → SemanticFormula U g →
      (∀ x ∈ U, 0 < g x) → SemanticFormula U (fun x => f x / g x)
  | root {f} : SemanticFormula U f → (∀ x ∈ U, 0 < f x) →
      SemanticFormula U (fun x => Real.sqrt (f x))
  | sum {I : Type} (s : Finset I) (f : I → E → ℝ) :
      (∀ i ∈ s, SemanticFormula U (f i)) → SemanticFormula U (fun x => ∑ i ∈ s, f i x)

/- Paper statements 385 (partial), 464 (partial). -/
theorem semantic_formula_analytic {U : Set E} {f : E → ℝ} (h : SemanticFormula U f) :
    AnalyticOnNhd ℝ f U := by
  induction h with
  | param L => exact fun x _ => L.analyticAt _
  | fixed a => exact fun _ _ => analyticAt_const
  | add _ _ ih ig => exact fun x hx => (ih x hx).fun_add (ig x hx)
  | mul _ _ ih ig => exact fun x hx => (ih x hx).fun_mul (ig x hx)
  | exp _ ih => exact fun x hx => (ih x hx).rexp'
  | divide _ _ hp ih ig =>
    exact fun x hx => (ih x hx).fun_div (ig x hx) (hp x hx).ne'
  | root _ hp ih =>
    exact fun x hx => (Real.contDiffAt_sqrt (hp x hx).ne').analyticAt.comp (ih x hx)
  | sum s f _ ih => exact s.analyticOnNhd_sum ih

/- Paper statements 463 (partial), 464 (partial). -/
theorem semantic_fixed_minor {I : Type} [Fintype I] [DecidableEq I]
    (U : Set E) (M : E → Matrix I I ℝ)
    (h : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) U) :
    AnalyticOnNhd ℝ (fun x => (M x).det) U := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticOnNhd_sum
  intro σ _
  intro x hx
  apply AnalyticAt.fun_mul analyticAt_const
  exact Finset.analyticAt_prod _ (fun i _ => h (σ i) i x hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/- Paper statements 348 (partial), 385 (partial). -/
theorem semantic_generic_live {J X : Type} [Fintype X] {r : ℕ}
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E) (op : IsOpen U)
    (conn : IsPreconnected U) (Z : E → X → J → ℝ) (sel : Fin r → J)
    (p : X → ℝ) (h : X → V r)
    (analytic : ∀ x i, SemanticFormula U (fun θ => Z θ x (sel i)))
    (hh : ∀ i j, ∑ x, p x*h x i*h x j = if i=j then 1 else 0)
    (w : E) (hw : w ∈ U) (s : ℝ) (hs : 0 < s)
    (hv : ∀ x i, Z w x (sel i) = s*h x i) :
    ∀ᵐ θ ∂μ, θ ∈ U → Function.Injective
      (fun a : V r => fun j => ∑ k, (∑ x, p x * h x k * Z θ x j) * a k) := by
  let M := fun θ => semanticValueMoment p h (fun x i => Z θ x (sel i))
  have ha : AnalyticOnNhd ℝ (fun θ => (M θ).det) U := by
    apply semantic_fixed_minor
    intro i j
    exact semantic_formula_analytic (.sum Finset.univ
      (fun x θ => p x * h x j * Z θ x (sel i))
      (fun x _ => .mul (.fixed _) (analytic x i)))
  have hn := pattern_analytic_minor_null μ U op conn _ ha w hw
    (semantic_value_minor_nonzero p h _ s hs.ne' hh hv)
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro θ hbad
  by_contra h'
  exact hbad (fun hθ => semantic_live_rank _ sel p h (fun hz => h' ⟨hθ,hz⟩))

/- Paper statements 464 (partial), 465 (partial). -/
theorem semantic_finite_schedule (μ : Measure E) [μ.IsAddHaarMeasure]
    (Ψ : ℝ → E → ℝ) (w : E)
    (hw : Ψ 0 w ≠ 0)
    (ha : AnalyticOnNhd ℝ (fun ρ => Ψ ρ w) univ)
    (hs : ∀ ρ, AnalyticOnNhd ℝ (Ψ ρ) univ) :
    ∀ᵐ ρ ∂(volume : Measure ℝ), ∀ᵐ θ ∂μ, Ψ ρ θ ≠ 0 := by
  have hn := pattern_analytic_minor_null volume univ isOpen_univ isPreconnected_univ
    _ ha 0 (mem_univ _) hw
  have hgood : ∀ᵐ ρ ∂(volume : Measure ℝ), Ψ ρ w ≠ 0 := by
    simpa only [ae_iff,ne_eq,not_not,univ_inter] using hn
  filter_upwards [hgood] with ρ hρ
  have hp := pattern_analytic_minor_null μ univ isOpen_univ isPreconnected_univ
    _ (hs ρ) w (mem_univ w) hρ
  simpa only [ae_iff,ne_eq,not_not,univ_inter] using hp

end

end LTIntRelease.LTInt.P05

