/- Formation and reuse of semantic structures.
Related numbered paper statements: 463, 464. -/
import LTIntRelease.Chapter06.Core.LegacySixBlocks

import LTIntRelease.Chapter06.Core.LegacyAnalyticNull

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace LTIntRelease.LTInt.P05

open LTIntRelease.Literature.ModernCausal

open LocalMaps DenseHeads HeadKernel DenseDecoder

open scoped BigOperators

noncomputable section

open Matrix MeasureTheory

def semanticReportMinor (u v D : V 3) : ℝ :=
  (!![u 0, v 0, D 0; u 1, v 1, D 1; u 2, v 2, D 2] : Matrix (Fin 3) (Fin 3) ℝ).det

theorem semantic_report_det (d δ : ℝ) (hd : 0 < d) (hδ : 0 < δ) :
    let a : V 3 := ![d/4,-d/4,d/4]
    let v : V 3 := ![1,1,-1]
    let w : V 3 := ![1,-1,-1]
    semanticReportMinor a (a + δ • v) w ≠ 0 := by
  intro a v w
  have e : semanticReportMinor a (a + δ • v) w = -(d*δ) := by
    simp [semanticReportMinor,Matrix.det_fin_three,a,v,w]
    ring
  rw [e]
  exact neg_ne_zero.mpr (mul_ne_zero hd.ne' hδ.ne')

/- Paper statement 464 (partial). -/
theorem semantic_argmax_margin (a b da db δ d : ℝ)
    (gap : b + d ≤ a) (sm : 2*δ < d) (ha : -δ ≤ da) (hb : db ≤ δ) :
    b + db < a + da := by linarith

variable {X : Type} [Fintype X] {r : ℕ}

def semanticMoment (p τ : X → ℝ) (T : X → V 3) : V 3 :=
  ∑ x, (p x * τ x) • T x

theorem semantic_shift_moment (p τ : X → ℝ) (T : X → V 3)
    (ht : ∑ x, p x * τ x^2 = 1) (v : V 3) :
    semanticMoment p τ (fun x => T x + τ x • v) = semanticMoment p τ T + v := by
  have e : ∀ x, p x * τ x * τ x = p x * τ x^2 := fun x => by ring
  simp only [semanticMoment,smul_add,smul_smul,e,Finset.sum_add_distrib,
    ← Finset.sum_smul,ht,one_smul]

/- Paper statement 464 (partial). -/
theorem semantic_joint_witness {A : Type} [Fintype A]
    (μ : A → ℝ) (h V₅ : A → V 3) (s : ℝ) (hs : 0 < s)
    (hh : ∀ i j, ∑ x, μ x*h x i*h x j = if i=j then 1 else 0)
    (hV : ∀ x, V₅ x = s • h x) (p τ : X → ℝ) (T Y Y' : X → V 3)
    (ht : ∑ x, p x * τ x^2 = 1) (d δ : ℝ) (hd : 0 < d) (hδ : 0 < δ)
    (ha : semanticMoment p τ T = ![d/4,-d/4,d/4])
    (hy : ∀ x, Y x = T x + τ x • (δ • (![1,1,-1] : V 3)))
    (hy' : ∀ x, Y' x = Y x + τ x • (-(![1,-1,-1] : V 3))) :
    semanticReportMinor (semanticMoment p τ T) (semanticMoment p τ Y)
      (semanticMoment p τ Y - semanticMoment p τ Y') ≠ 0 ∧
      (semanticValueMoment μ h V₅).det ≠ 0 := by
  refine ⟨?_,semantic_value_minor_nonzero μ h V₅ s hs.ne' hh
    (fun x i => congrFun (hV x) i)⟩
  have hdel : semanticMoment p τ Y - semanticMoment p τ Y' = ![1,-1,-1] := by
    rw [funext hy',semantic_shift_moment p τ Y ht]
    abel
  rw [hdel,funext hy,semantic_shift_moment p τ T ht,ha]
  exact semantic_report_det d δ hd hδ

theorem semantic_live_rank {J : Type} (Z : X → J → ℝ) (sel : Fin r → J)
    (μ : X → ℝ) (h : X → V r)
    (hn : (semanticValueMoment μ h (fun x k => Z x (sel k))).det ≠ 0) :
    Function.Injective (fun a : V r => fun j =>
      ∑ k, (∑ x, μ x * h x k * Z x j) * a k) := by
  have hi : Function.Injective (semanticValueMoment μ h (fun x k => Z x (sel k))).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  intro u v he
  exact hi (funext (fun k => congrFun he (sel k)))

def semanticAffineRows {J : Type} (sel : Fin r → J) : Option (Fin r) → Option J :=
  Option.map sel

/- Paper statement 463 (partial). -/
theorem semantic_homogeneous_minor {J : Type} [Fintype J] [DecidableEq J]
    (Z : Option (Fin r) → J → ℝ) (sel : Fin r → J) (s : ℝ) (hs : 0 < s)
    (hv : ∀ x k, Z x (sel k) = if x = some k then s else 0) :
    ((naturalHomogeneousTable Z).submatrix (semanticAffineRows sel) id).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  have h : ∀ k, u (some k) = v (some k) := by
    intro k
    have e := congrFun he (some k)
    apply mul_left_cancel₀ hs.ne'
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix,semanticAffineRows,
      naturalHomogeneousTable,hv,ite_mul] using e
  funext x
  cases x with
  | some k => exact h k
  | none =>
    have e := congrFun he none
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix,semanticAffineRows,
      naturalHomogeneousTable,Fintype.sum_option,h] using e

end

end LTIntRelease.LTInt.P05

