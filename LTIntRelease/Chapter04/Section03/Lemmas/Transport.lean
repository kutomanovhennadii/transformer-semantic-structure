/- Helper lemma of Section 4.3: transport of the factor algebra along invertible
transformations (Theorem 347, item 5). -/
import LTIntRelease.Chapter04.Section03.Definitions
import LTIntRelease.Chapter04.Core.FunctionalCompletion

namespace LTIntRelease.LTInt.Ch4
noncomputable section

theorem fiberAlgebra_transport {D D' B B' : Type*} (Y : D → B) (Y' : D' → B') (a : D ≃ D')
    (w : B ≃ B') (hY : ∀ d, Y' (a d) = w (Y d)) (h : D → ℝ) :
    h ∈ P03.fiberAlgebra Y ↔ (h ∘ a.symm) ∈ P03.fiberAlgebra Y' := by
  constructor
  · intro hh e e' hee
    have h1 : Y (a.symm e) = Y (a.symm e') := by
      apply w.injective
      rw [← hY, ← hY]
      simpa using hee
    exact hh _ _ h1
  · intro hh d d' hdd
    have h1 : Y' (a d) = Y' (a d') := by
      rw [hY, hY, hdd]
    have := hh _ _ h1
    simpa using this

end
end LTIntRelease.LTInt.Ch4
