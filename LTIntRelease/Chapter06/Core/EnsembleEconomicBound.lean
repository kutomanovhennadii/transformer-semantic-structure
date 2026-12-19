/- Formation and reuse of semantic structures.
Related numbered paper statements: 384, 444. -/
import LTIntRelease.Chapter06.Core.ResourceConsequences
import Mathlib

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators

-- Algebraic conclusion of I11 after the actual joint pair and spectral
-- estimates. These estimates are analytic bridges; not postulated facts
-- about every trained transformer.
theorem ensemble_joint_economic_rms (a b B ρ κ err : ℝ)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hρ : ρ < 1)
    (ha : a ≤ b + ρ*B) (herr : err^2 ≤ κ*B^2) :
    err ≤ Real.sqrt κ*((b+B-a)/(1-ρ)) := by
  have hsq : (Real.sqrt κ*B)^2 = κ*B^2 := by
    rw [mul_pow, Real.sq_sqrt hκ]
  have hbound : err ≤ Real.sqrt κ*B := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg κ) hB)
    rwa [hsq]
  exact hbound.trans
    (mul_le_mul_of_nonneg_left (resource_slack a b B ρ hρ ha) (Real.sqrt_nonneg κ))

/- Paper statement 384 (partial). -/
theorem ensemble_joint_economic_sq (a b B ρ κ err : ℝ)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hρ : ρ < 1) (he : 0 ≤ err)
    (ha : a ≤ b + ρ*B) (herr : err^2 ≤ κ*B^2) :
    err^2 ≤ κ*((b+B-a)/(1-ρ))^2 := by
  have H := ensemble_joint_economic_rms a b B ρ κ err hB hκ hρ ha herr
  have hs : (Real.sqrt κ*((b+B-a)/(1-ρ)))^2 =
      κ*((b+B-a)/(1-ρ))^2 := by
    rw [mul_pow, Real.sq_sqrt hκ]
  rw [← hs]
  have hh : 0 ≤ Real.sqrt κ*((b+B-a)/(1-ρ)) - err := sub_nonneg.mpr H
  have hsum : 0 ≤ Real.sqrt κ*((b+B-a)/(1-ρ)) + err := by linarith
  nlinarith [mul_nonneg hh hsum]

-- Exact scalar composition of the natural and jointly economic bounds.
/- Paper statement 444 (partial). -/
theorem ensemble_joint_defect_rms (d n e a b B ρ κ c L : ℝ)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hρ : ρ < 1)
    (ha : a ≤ b + ρ*B) (he : e^2 ≤ κ*B^2)
    (hn : n ≤ Real.sqrt (2*c*L)) (hd : d ≤ n+e) :
    d ≤ Real.sqrt (2*c*L)+Real.sqrt κ*((b+B-a)/(1-ρ)) :=
  hd.trans (add_le_add hn (ensemble_joint_economic_rms a b B ρ κ e hB hκ hρ ha he))

end LTIntRelease.LTInt.P05


