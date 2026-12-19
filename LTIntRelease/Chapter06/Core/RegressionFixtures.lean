/- Formation and reuse of semantic structures.
Related numbered paper statements: 341, 353. -/
import LTIntRelease.Chapter06.Core.TheoremS

import LTIntRelease.Chapter06.Core.SC6Closure

import LTIntRelease.Chapter06.Core.LegacyAnchoredRiskCertificates

import LTIntRelease.Chapter06.Core.LegacyIndexStrictWitness

import LTIntRelease.Chapter06.Core.LegacyTreeSelectedCommonProfile

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

-- These are finite analytical regression fixtures. They do not
-- assert that a particular trained network realizes the fixture.

def regressionSign (b : Bool) : ℝ := if b then 1 else -1

/- Paper statement 341 (partial). -/
theorem regression_repetition_cancellation (a : ℝ) :
    (∑ b : Bool, regressionSign b*a)=0 := by
  simp [Fintype.sum_bool,regressionSign]

def regressionMixed (t s c : ℝ) : ℝ := (t+s)*c

/- Paper statement 353 (full). -/
theorem regression_mixed_bypass (s c : ℝ) (hs : s^2=1) (hc : c^2=1) :
    regressionMixed s s c=2*s*c ∧
    regressionMixed 0 s c=s*c ∧
    (regressionMixed s s c-regressionMixed 0 s c)*(s*c)=1 := by
  unfold regressionMixed
  constructor
  · ring
  constructor
  · ring
  · calc
      _=s^2*c^2 := by ring
      _=1 := by rw [hs,hc]; norm_num

-- Sharp rarity amplification: a centered indicator has variance p(1-p).

end LTIntRelease.LTInt.P05

