/- Chapter 2, Section 2.9 of the paper: "The Law of Language and Partial Observation".
Definitions 159, 161, 163, 165 and Proposition 167. -/
import LTIntRelease.Chapter02.Section09.Lemmas

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w x

/-! ### Definition 159. Finite probabilistic language -/

/- Definition 159: `IsText`, `Text` and `FiniteLanguage` in `Section09/Definitions.lean`. -/

/-! ### Definition 161. Cylinder, continuation law, and text context -/

/- Definition 161: `FiniteLanguage.cyl`, `FiniteLanguage.P`, `FiniteLanguage.cont`,
`FiniteLanguage.IsTextContext`, `FiniteLanguage.ctxLaw` and `FiniteLanguage.IsAdmissibleFamily` in
`Section09/Definitions.lean`. -/

/-! ### Definition 163. Hierarchy of continuation observations -/

/- Definition 163: `ObsHierarchy` and `FiniteLanguage.levelLaw` in `Section09/Definitions.lean`. -/

/-! ### Definition 165. Joint distribution -/

/- Definition 165: `FiniteLanguage.jointMass` and `FiniteLanguage.jointDist` in
`Section09/Definitions.lean`. -/

/-! ### Proposition 167. Refinement law and generating process -/

/-- Proposition 167. The refinement law of the continuation laws of a finite probabilistic language, the
transfer of equality of laws up to a horizon to the refined prefixes, and the generation of strings by
a process whose states carry laws with the refinement property. In items 1 and 2 the laws `P_x`,
`P_{x'}` are defined for prefixes of positive mass, as in Definition 161. Item 3 is stated for states
with laws on strings in the sense of `IsPrefixLaw` (the cylinder masses of `L` are such a law,
`FiniteLanguage.isPrefixLaw_P`), so the prefixes of a language are an instance. -/
theorem refinement_law {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ}
    {Cfg : Type w} {PT : Type w} {Fill : PT → Type w}
    (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill) :
    -- 1. the refinement law
    (∀ x a : List Sym, 0 < L.P (x ++ a) → ∀ w : List Sym,
      L.cont (x ++ a) w = L.cont x (a ++ w) / L.cont x a) ∧
    -- 2. equality of the laws up to the horizon `h` is inherited by the refined prefixes
    (∀ (x x' a : List Sym) (h : ℕ), 0 < L.P x → 0 < L.P x' →
      (∀ w : List Sym, w.length ≤ h → L.cont x w = L.cont x' w) →
      0 < L.cont x a → a.length ≤ h →
        L.cont x' a = L.cont x a ∧ 0 < L.cont x' a ∧
        ∀ w : List Sym, w.length ≤ h - a.length →
          L.cont (x ++ a) w = L.cont (x' ++ a) w) ∧
    -- 3. a process with refinements generates strings with the probabilities of the state law
    (∀ {St : Type x} (P : St → List Sym → ℝ) (D : Sym → St → St),
      (∀ σ, IsPrefixLaw (P σ)) →
      (∀ σ a w, 0 < P σ [a] → P (D a σ) w = P σ (a :: w) / P σ [a]) →
      ∀ (σ : St) (w : List Sym), P01R.genProb P D σ w = P σ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a h w
    exact refine_law L.str L.μ_nonneg h w
  · intro x x' a h _ _ heq hpos ha
    exact refine_horizon L.str L.μ_nonneg heq ha hpos
  · intro St P D hP hD σ w
    refine genProb_eq P D (fun σ => (hP σ).1) (fun σ w => (hP σ).2.1 w) ?_ hD σ w
    intro σ a w h0
    have h1 := (hP σ).2.2 [a] w
    have h2 := (hP σ).2.1 (a :: w)
    simp only [List.singleton_append] at h1
    linarith

end

end LTIntRelease.LTInt.Ch2
