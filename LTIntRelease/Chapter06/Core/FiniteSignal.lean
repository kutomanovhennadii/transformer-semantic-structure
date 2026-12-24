/- Formation and reuse of semantic structures.
In the paper: Sections 6.2, 6.3.
Related paper statements: Lemma 573, Definition 585, Theorem 589. -/
import Mathlib
import LTIntRelease.Chapter02.Revised.Contrasts
import LTIntRelease.Chapter05.Core.LadderTraining

open scoped BigOperators
namespace LTIntRelease.LTInt.P05

section Partition
variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]
variable {V : Type*} [AddCommMonoid V]

def classSum (sigma : X → S) (f : X → V) (s : S) : V :=
  ∑ x, if sigma x = s then f x else 0

theorem classSum_total (sigma : X → S) (f : X → V) :
    (∑ s, classSum sigma f s) = ∑ x, f x := by
  classical
  unfold classSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

end Partition

section ScalarPartition
variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]

theorem classSum_mul_right (sigma : X → S) (d : X → ℝ)
    (a : S → ℝ) :
    (∑ x, d x * a (sigma x)) =
      ∑ s, classSum sigma d s * a s := by
  classical
  unfold classSum
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [ite_mul, zero_mul]
  simp

/- Paper: Definition 585 "Labeled sample" (Section 6.3). -/
noncomputable def classMass (sigma : X → S) (w : X → ℝ) (s : S) : ℝ :=
  classSum sigma w s

/- Paper: Definition 585 "Labeled sample" (Section 6.3). -/
noncomputable def classMean (sigma : X → S) (w f : X → ℝ) (s : S) : ℝ :=
  classSum sigma (fun x => w x * f x) s / classMass sigma w s

theorem classMean_mass (sigma : X → S) (w f : X → ℝ) (s : S)
    (hm : classMass sigma w s ≠ 0) :
    classMass sigma w s * classMean sigma w f s =
      classSum sigma (fun x => w x * f x) s := by
  unfold classMean
  field_simp

theorem classMass_total (sigma : X → S) (w : X → ℝ) :
    (∑ s, classMass sigma w s) = ∑ x, w x :=
  classSum_total sigma w

theorem classMean_total (sigma : X → S) (w f : X → ℝ)
    (hm : ∀ s, classMass sigma w s ≠ 0) :
    (∑ s, classMass sigma w s * classMean sigma w f s) =
      ∑ x, w x * f x := by
  calc
    _ = ∑ s, classSum sigma (fun x => w x * f x) s := by
      apply Finset.sum_congr rfl
      intro s hs
      exact classMean_mass sigma w f s (hm s)
    _ = _ := classSum_total sigma _

theorem weighted_class_residual_zero (sigma : X → S)
    (w f : X → ℝ) (s : S) (hm : classMass sigma w s ≠ 0) :
    classSum sigma (fun x => w x * (f x - classMean sigma w f (sigma x))) s = 0 := by
  classical
  have h :
      classSum sigma (fun x => w x * (f x - classMean sigma w f (sigma x))) s =
      classSum sigma (fun x => w x * f x) s -
        classMass sigma w s * classMean sigma w f s := by
    unfold classMass classSum
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxs : sigma x = s
    · simp [hxs, mul_sub]
    · simp [hxs]
  rw [h, classMean_mass sigma w f s hm, sub_self]

theorem weighted_residual_orthogonal (sigma : X → S)
    (w f : X → ℝ) (a : S → ℝ)
    (hm : ∀ s, classMass sigma w s ≠ 0) :
    (∑ x, w x * (f x - classMean sigma w f (sigma x)) * a (sigma x)) = 0 := by
  rw [classSum_mul_right sigma (fun x => w x * (f x - classMean sigma w f (sigma x))) a]
  simp [weighted_class_residual_zero sigma w f _ (hm _)]

-- Centered cross moment identity. No class-independence hypothesis is needed.
theorem total_cross_moment (sigma : X → S) (w d a : X → ℝ)
    (hm : ∀ s, classMass sigma w s ≠ 0) :
    (∑ x, w x * d x * a x) =
      (∑ s, classMass sigma w s * classMean sigma w d s * classMean sigma w a s) +
      (∑ x, w x * (d x - classMean sigma w d (sigma x)) *
        (a x - classMean sigma w a (sigma x))) := by
  classical
  let D := classMean sigma w d
  let A := classMean sigma w a
  have h1 := weighted_residual_orthogonal sigma w d A hm
  have h2 := weighted_residual_orthogonal sigma w a D hm
  have h3 :
      (∑ x, w x * D (sigma x) * A (sigma x)) =
        ∑ s, classMass sigma w s * D s * A s := by
    calc
      _ = ∑ x, w x * (D (sigma x) * A (sigma x)) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = ∑ s, classSum sigma w s * (D s * A s) :=
        classSum_mul_right sigma w (fun s => D s * A s)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        unfold classMass
        ring
  change (∑ x, w x * d x * a x) =
    (∑ s, classMass sigma w s * D s * A s) +
    (∑ x, w x * (d x - D (sigma x)) * (a x - A (sigma x)))
  calc
    _ = ∑ x, (w x * D (sigma x) * A (sigma x) +
        w x * (d x - D (sigma x)) * A (sigma x) +
        w x * (a x - A (sigma x)) * D (sigma x) +
        w x * (d x - D (sigma x)) * (a x - A (sigma x))) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      change _ + (∑ x, w x * (d x - D (sigma x)) * A (sigma x)) +
        (∑ x, w x * (a x - A (sigma x)) * D (sigma x)) + _ = _
      rw [h1, h2, h3]
      ring

-- Separate the between-class covariance from the product of means.
theorem between_cross_moment {S : Type*} [Fintype S]
    (p D A : S → ℝ) (hp : ∑ s, p s = 1) :
    (∑ s, p s * D s * A s) =
      (∑ s, p s * D s) * (∑ s, p s * A s) +
      ∑ s, p s * (D s - ∑ t, p t * D t) * (A s - ∑ t, p t * A t) := by
  let md := ∑ s, p s * D s
  let ma := ∑ s, p s * A s
  change _ = md * ma + ∑ s, p s * (D s - md) * (A s - ma)
  have h :
      (∑ s, p s * (D s - md) * (A s - ma)) =
        (∑ s, p s * D s * A s) - md * ma := by
    calc
      _ = ∑ s, (p s * D s * A s - p s * D s * ma -
        md * (p s * A s) + p s * (md * ma)) := by
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.sum_mul, hp]
        change _ - md * ma - md * ma + 1 * (md * ma) = _
        ring
  rw [h]
  ring

end ScalarPartition

section MatrixReader
variable {X S I J : Type*} [Fintype X] [Fintype S] [DecidableEq S]

-- Outer-product equality for all coordinates; no fixed dimension or scalar reduction.
/- Paper: Lemma 573 "Gradient with respect to an element" (Section 6.2). -/
theorem classReader_force (sigma : X → S) (delta : X → I → ℝ)
    (alpha : S → J → ℝ) :
    (fun i j => ∑ x, delta x i * alpha (sigma x) j) =
      fun i j => ∑ s, classSum sigma (fun x => delta x i) s * alpha s j := by
  funext i j
  exact classSum_mul_right sigma (fun x => delta x i) (fun s => alpha s j)

/- Paper: Theorem 589 "Gradient contributions and their balance" (Section 6.3). -/
theorem matrix_total_cross_moment (sigma : X → S) (w : X → ℝ)
    (d : X → I → ℝ) (a : X → J → ℝ)
    (hm : ∀ s, classMass sigma w s ≠ 0) :
    (fun i j => ∑ x, w x * d x i * a x j) =
      fun i j =>
        (∑ s, classMass sigma w s *
          classMean sigma w (fun x => d x i) s *
          classMean sigma w (fun x => a x j) s) +
        (∑ x, w x *
          (d x i - classMean sigma w (fun z => d z i) (sigma x)) *
          (a x j - classMean sigma w (fun z => a z j) (sigma x))) := by
  funext i j
  exact total_cross_moment sigma w (fun x => d x i) (fun x => a x j) hm

/- Paper: Theorem 589 "Gradient contributions and their balance" (Section 6.3). -/
theorem represented_indicator_balance {E : Type*} [Fintype E]
    (delta : X → I → ℝ) (a : E → X → ℝ) (coeff : E → ℝ)
    (indicator : X → ℝ)
    (hrep : ∀ x, indicator x = ∑ e, coeff e * a e x)
    (hbal : ∀ e i, (∑ x, delta x i * a e x) = 0) :
    ∀ i, (∑ x, delta x i * indicator x) = 0 := by
  intro i
  classical
  calc
    _ = ∑ x, ∑ e, coeff e * (delta x i * a e x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hrep, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    _ = ∑ e, coeff e * (∑ x, delta x i * a e x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := by simp [hbal]

end MatrixReader

end LTIntRelease.LTInt.P05
