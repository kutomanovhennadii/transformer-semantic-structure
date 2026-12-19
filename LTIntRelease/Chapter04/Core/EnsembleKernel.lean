/- Operational factorization and semantic capacity.
Related numbered paper statements: 215. -/
import LTIntRelease.Chapter02.Revised.Ladder
import Mathlib

namespace LTIntRelease.LTInt.P03
open Finset
open scoped BigOperators

-- Reuse the existing finite push and stochastic interpretation.
-- The equality is linear in weights; probability laws are the nonnegative
-- normalized specialization. Point masses suffice for the converse.
/- Paper statement 215 (partial). -/
theorem ensemblePush_eq_interpreted {X A : Type*}
    [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    (q : X → A) (μ : X → ℝ) :
    P01R.push q μ =
      P01R.interpreted (fun x a => if q x = a then 1 else 0) μ := by
  funext a
  unfold P01R.push P01R.interpreted
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : q x = a <;> simp [h]

/- Paper statement 215 (partial). -/
theorem ensembleInterpreted_comp {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (K : X → Y → ℝ) (L : Y → Z → ℝ) (μ : X → ℝ) :
    P01R.interpreted L (P01R.interpreted K μ) =
      P01R.interpreted (fun x z => ∑ y, K x y * L y z) μ := by
  funext z
  unfold P01R.interpreted
  calc
    (∑ y, (∑ x, μ x * K x y) * L y z) =
        ∑ y, ∑ x, μ x * K x y * L y z := by
          simp_rw [Finset.sum_mul]
    _ = ∑ x, ∑ y, μ x * K x y * L y z := Finset.sum_comm
    _ = ∑ x, μ x * (∑ y, K x y * L y z) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

/- Paper statement 215 (partial). -/
def ensembleKernelLumps {X Y A B : Type*}
    [Fintype Y] [DecidableEq B]
    (q : X → A) (p : Y → B) (K : X → Y → ℝ) (k : A → B → ℝ) : Prop :=
  ∀ x b, P01R.push p (K x) b = k (q x) b

/- Paper statement 215 (partial). -/
theorem ensembleKernel_action_iff {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (q : X → A) (p : Y → B) (K : X → Y → ℝ) (k : A → B → ℝ) :
    ensembleKernelLumps q p K k ↔
      ∀ μ : X → ℝ, P01R.push p (P01R.interpreted K μ) =
        P01R.interpreted k (P01R.push q μ) := by
  constructor
  · intro h μ
    have hrow :
        (fun x b => ∑ y, K x y * (if p y = b then (1 : ℝ) else 0)) =
        (fun x b => ∑ a, (if q x = a then (1 : ℝ) else 0) * k a b) := by
      funext x b
      calc
        _ = P01R.push p (K x) b :=
          (congrFun (ensemblePush_eq_interpreted p (K x)) b).symm
        _ = k (q x) b := h x b
        _ = _ := by simp [ite_mul]
    rw [ensemblePush_eq_interpreted p (P01R.interpreted K μ),
        ensemblePush_eq_interpreted q μ,
        ensembleInterpreted_comp, ensembleInterpreted_comp, hrow]
  · intro h x b
    let μ : X → ℝ := fun x' => if x' = x then 1 else 0
    have hK : P01R.interpreted K μ = K x := by
      funext y
      simp [P01R.interpreted, μ, ite_mul]
    have hqμ : P01R.push q μ =
        (fun a => if q x = a then (1 : ℝ) else 0) := by
      rw [ensemblePush_eq_interpreted q μ]
      funext a
      simp [P01R.interpreted, μ, ite_mul]
      rw [Finset.sum_eq_single x]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have he := congrFun (h μ) b
    rw [hK, hqμ] at he
    simpa [P01R.interpreted, ite_mul] using he

end LTIntRelease.LTInt.P03

