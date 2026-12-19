/- Language and internal semantic homomorphisms.
Related numbered paper statements: 439. -/
import LTIntRelease.Chapter04.Core.EnsembleRefinement
import LTIntRelease.Chapter04.Core.EnsembleKernel
import LTIntRelease.Chapter06.Core.EnsembleEconomicBound
import LTIntRelease.Chapter08.Core.EnsembleSignatureBound

namespace LTIntRelease.LTInt.P07
open Finset
open scoped BigOperators

-- ALG-02/17/35: changes in two overlapping functional contributions
-- can cancel at the common reader; separate nonzero effects are not errors.
theorem ensemble_regression_overlap_compensation (a b x : ℝ) (hx : x ≠ 0) :
    a+x ≠ a ∧ b-x ≠ b ∧ (a+x)+(b-x) = a+b := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hx
    linarith
  · intro h
    apply hx
    linarith
  · ring

-- ALG-37/38/44: the scalar estimate does not impose zero natural loss
-- or zero price gap. Here L=1/2 and C-a=1, with a nonzero residual.
theorem ensemble_regression_nonzero_residue :
    0 < (1:ℝ)/2 ∧ 0 < (1:ℝ)+1-1 ∧
      (2:ℝ) ≤ Real.sqrt (2*1*((1:ℝ)/2))+
        Real.sqrt (1:ℝ)*(((1:ℝ)+1-1)/(1-0)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact P05.ensemble_joint_defect_rms 2 1 1 1 1 1 0 1 1 (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Real.sqrt_one]) (by norm_num)

-- J5/J6: a mandatory missing/failed row with unit penalty cannot be
-- hidden in an aggregate smaller than its own weight.
/- Paper statement 439 (partial). -/
theorem ensemble_regression_uncovered_status {D : Type*} [Fintype D]
    (w loss : D → ℝ) (hw : ∀ d, 0 ≤ w d) (hl : ∀ d, 0 ≤ loss d)
    (d : D) (hbad : loss d = 1) :
    ¬ (∑ e, w e*loss e) < w d := by
  have h := diagnostic_row_le w loss hw hl d
  rw [hbad, mul_one] at h
  exact not_lt_of_ge h

-- ALG-09/28/43: a real two-step relation lifts its actual intermediate
-- value; a different endpoint cannot be produced by the same two steps.
theorem ensemble_regression_actual_two_steps :
    P03.ensembleComp (fun x y : Bool => y = !x)
      (fun x y : Bool => y = !x) true true ∧
    ¬ P03.ensembleComp (fun x y : Bool => y = !x)
      (fun x y : Bool => y = !x) true false := by
  constructor
  · exact ⟨false, rfl, rfl⟩
  · rintro ⟨y, hy, hz⟩
    cases y with
    | false =>
      change false = true at hz
      cases hz
    | true =>
      change true = false at hy
      cases hy

end LTIntRelease.LTInt.P07
