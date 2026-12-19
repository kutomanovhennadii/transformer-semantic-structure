/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LiveHessianChain

import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

namespace LTIntRelease.LTInt.P05

open Set ContinuousLinearMap

noncomputable section

section TypedOperators

variable {E F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure LiveC2 (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  domain : Set E
  run : E→F
  d : E→E→L[ℝ] F
  dd : E→E→L[ℝ] (E→L[ℝ] F)
  L : ℝ
  K : ℝ
  L0 : 0≤L
  K0 : 0≤K
  first : ∀ z∈domain,HasFDerivAt run (d z) z
  second : ∀ z∈domain,HasFDerivAt d (dd z) z
  firstBound : ∀ z∈domain,‖d z‖≤L
  secondBound : ∀ z∈domain,‖dd z‖≤K

end TypedOperators

section FiniteLiveChain

variable (T : ℕ→Type*) [∀ n,NormedAddCommGroup (T n)]
  [∀ n,NormedSpace ℝ (T n)]

variable (O : ∀ n,LiveC2 (T n) (T (n+1)))

end FiniteLiveChain

end

end LTIntRelease.LTInt.P05

