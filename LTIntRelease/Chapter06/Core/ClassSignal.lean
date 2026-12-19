/- Formation and reuse of semantic structures.
Related numbered paper statements: 339. -/
import LTIntRelease.Chapter06.Core.Element

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators

noncomputable section

section Class

variable {X S I J U : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype U] [DecidableEq U]

-- Full (5.3), coordinatewise matrix equality, including the global-mean term.

theorem total_matrix_force (sigma : X → S) (w : X → ℝ)
    (d : X → I → ℝ) (a : X → J → ℝ)
    (hm : ∀ s, classMass sigma w s ≠ 0) (hw : ∑ x, w x = 1) :
    (fun i j => ∑ x, w x * d x i * a x j) =
      fun i j =>
        (∑ x, w x * d x i) * (∑ x, w x * a x j) +
        (∑ s, classMass sigma w s *
          (classMean sigma w (fun x => d x i) s - ∑ x, w x * d x i) *
          (classMean sigma w (fun x => a x j) s - ∑ x, w x * a x j)) +
        (∑ x, w x *
          (d x i - classMean sigma w (fun z => d z i) (sigma x)) *
          (a x j - classMean sigma w (fun z => a z j) (sigma x))) := by
  funext i j
  let D := classMean sigma w (fun x => d x i)
  let A := classMean sigma w (fun x => a x j)
  have hp : ∑ s, classMass sigma w s = 1 := by
    rw [classMass_total sigma w,hw]
  rw [total_cross_moment sigma w (fun x => d x i) (fun x => a x j) hm]
  have hb := between_cross_moment (classMass sigma w) D A hp
  rw [show (∑ s, classMass sigma w s * D s) = ∑ x, w x * d x i from
        classMean_total sigma w (fun x => d x i) hm,
      show (∑ s, classMass sigma w s * A s) = ∑ x, w x * a x j from
        classMean_total sigma w (fun x => a x j) hm] at hb
  rw [hb]

-- S(2v), no assumption that the two role groups are statistically independent.
-- hzero is the conditional-sum form of genuine combination for each coordinate;
-- derive it from the original language contract at the call site.

theorem single_role_value_signal_zero (role : X → U) (w : X → ℝ)
    (d : X → I → ℝ) (a : U → J → ℝ)
    (hzero : ∀ u i, classSum role (fun x => w x * d x i) u = 0) :
    (fun i j => ∑ x, w x * d x i * a (role x) j) = 0 := by
  funext i j
  rw [classSum_mul_right role (fun x => w x * d x i) (fun u => a u j)]
  simp [hzero]

-- If a reader depends only on its class, its within-class term vanishes.

/- Paper statement 339 (partial). -/
theorem reader_within_zero (sigma : X → S) (w : X → ℝ)
    (alpha : S → ℝ) (s : S) (hm : classMass sigma w s ≠ 0) :
    classMean sigma w (fun x => alpha (sigma x)) s = alpha s := by
  classical
  have hsum :
      classSum sigma (fun x => w x * alpha (sigma x)) s =
      classMass sigma w s * alpha s := by
    unfold classMass classSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxs : sigma x = s <;> simp [hxs]
  rw [classMean,hsum]
  field_simp [hm]

-- Exact indicator balance gives zero class total, not merely distinguishability.

theorem class_indicator_balance {B : Type*} [Fintype B]
    (sigma : X → S) (s : S) (delta : X → I → ℝ)
    (feat : B → X → ℝ) (coeff : B → ℝ)
    (hrep : ∀ x, (if sigma x = s then (1:ℝ) else 0) =
      ∑ b, coeff b * feat b x)
    (hbal : ∀ b i, (∑ x, delta x i * feat b x) = 0) :
    ∀ i, classSum sigma (fun x => delta x i) s = 0 := by
  intro i
  have hz := represented_indicator_balance delta feat coeff
    (fun x => if sigma x = s then (1:ℝ) else 0) hrep hbal i
  simpa [classSum,mul_ite] using hz

end Class

end

end LTIntRelease.LTInt.P05

