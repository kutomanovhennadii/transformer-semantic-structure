/- Language and internal semantic homomorphisms.
Related numbered paper statements: 445. -/
import LTIntRelease.Chapter08.Core.Core
import Mathlib

namespace LTIntRelease.LTInt.P07
open Finset
open scoped BigOperators

-- J6: the entire weighted sufficient signature is compared, not one
-- arbitrary coordinate of the signature. Failure/status rows stay separate.
/- Paper statement 445 (partial). -/
theorem ensembleWeightedBlock_threshold {I : Type*} [Fintype I] [DecidableEq I]
    (w e : I → ℝ) (B : Finset I) (γ E : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : 0 < ∑ i ∈ B, w i)
    (hE : (∑ i, w i*e i^2) ≤ E)
    (hgap : E < (∑ i ∈ B, w i)*(γ/2)^2) :
    (∑ i ∈ B, w i*e i^2)/(∑ i ∈ B, w i) < (γ/2)^2 := by
  apply (div_lt_iff₀ hB).mpr
  calc
    _ ≤ ∑ i, w i*e i^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun i _ _ => mul_nonneg (hw i) (sq_nonneg (e i)))
    _ ≤ E := hE
    _ < _ := by simpa [mul_comm] using hgap

end LTIntRelease.LTInt.P07

