/- Auxiliary lemmas for the proofs of Section 2.9 of the paper. They are not statements of the paper;
the statement is in `Section09.lean`. -/
import LTIntRelease.Chapter02.Section09.Definitions

namespace LTIntRelease.LTInt.Ch2
open Finset P01R
noncomputable section
universe u v w

namespace FiniteLanguage
variable {Sym : Type u} [Fintype Sym] [DecidableEq Sym] {eos : Sym} {N : ℕ} {Cfg : Type w}
  {PT : Type w} {Fill : PT → Type w} (L : FiniteLanguage.{u, v, w} Sym eos N Cfg PT Fill)

/-- The weights of a finite probabilistic language are nonnegative. -/
theorem μ_nonneg : ∀ ω, 0 ≤ L.μ ω := fun ω => (L.μ_pos ω).le

end FiniteLanguage

end

end LTIntRelease.LTInt.Ch2
