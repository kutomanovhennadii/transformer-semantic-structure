/- Formation and reuse of semantic structures.
Related numbered paper statements: 320, 329, 339, 341. -/
import LTIntRelease.Chapter06.Core.SignalModel

import LTIntRelease.Chapter06.Core.SoftmaxScore

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P01R

open scoped BigOperators

noncomputable section

section Language

variable {Ω A S I : Type*} [Fintype Ω] [DecidableEq Ω]
  [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

-- Exact language-dependent next-token mass, not an independent trace weight.

theorem prefix_weighted_score (μ : Ω → ℝ) (Y : Ω → List A)
    (x : List A) (grad : A → I → ℝ) (hm : 0 < cylP μ Y x) :
    (fun i => cylP μ Y x * ∑ a, contP μ Y x [a] * grad a i) =
      fun i => ∑ a, cylP μ Y (x ++ [a]) * grad a i := by
  funext i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  unfold contP
  field_simp [hm.ne']

-- A joint type/next-token mass is literally the original language's type
-- mass on the extended prefix. No assumption of deterministic type.

theorem weighted_type_next (μ : Ω → ℝ) (Y : Ω → List A)
    (unit : Ω → S) (hμ : ∀ ω, 0 ≤ μ ω)
    (x : List A) (s : S) (a : A) :
    typeMass μ Y unit x s *
      condLaw μ Y unit x s (cyl Y (x ++ [a])) =
      typeMass μ Y unit (x ++ [a]) s := by
  unfold condLaw
  rw [inter_eq_right.mpr (cyl_append_subset Y x [a])]
  change typeMass μ Y unit x s *
    (typeMass μ Y unit (x ++ [a]) s / typeMass μ Y unit x s) = _
  by_cases hz : typeMass μ Y unit x s = 0
  · have hle : typeMass μ Y unit (x ++ [a]) s ≤ typeMass μ Y unit x s := by
      unfold typeMass
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (cyl_append_subset Y x [a])) (fun ω _ _ => hμ ω)
    have hn : 0 ≤ typeMass μ Y unit (x ++ [a]) s := by
      unfold typeMass
      exact Finset.sum_nonneg (fun ω _ => hμ ω)
    have he : typeMass μ Y unit (x ++ [a]) s = 0 := by linarith
    simp [hz,he]
  · field_simp [hz]

theorem joint_type_mass_sum (μ : Ω → ℝ) (Y : Ω → List A)
    (unit : Ω → S) (x : List A) :
    (∑ s, typeMass μ Y unit x s) = cylP μ Y x := by
  unfold typeMass cylP
  exact Finset.sum_fiberwise (cyl Y x) unit μ

/- Paper statement 320 (partial). -/
theorem language_ladder_score (μ : Ω → ℝ) (Y : Ω → List A)
    (unit : Ω → S) (hμ : ∀ ω, 0 ≤ μ ω)
    (x : List A) (grad : A → I → ℝ) :
    (fun i => ∑ a, cylP μ Y (x ++ [a]) * grad a i) =
      fun i => ∑ s, typeMass μ Y unit x s *
        ∑ a, condLaw μ Y unit x s (cyl Y (x ++ [a])) * grad a i := by
  funext i
  calc
    _ = ∑ a, ∑ s, typeMass μ Y unit (x ++ [a]) s * grad a i := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_mul, joint_type_mass_sum μ Y unit (x ++ [a])]
    _ = ∑ s, ∑ a, typeMass μ Y unit (x ++ [a]) s * grad a i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← weighted_type_next μ Y unit hμ x s a]
      ring

end Language

section Zone

variable {X S U I J : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype U] [DecidableEq U]

-- Identity G_s=P_Z(s)D_s, with δ containing P(ξ) exactly once.

/- Paper statement 341 (partial). -/
theorem class_repetition_signal (sigma : X → S) (P : X → ℝ)
    (delta : X → I → ℝ) (s : S) (i : I)
    (hP : ∀ x, P x ≠ 0) (hm : classMass sigma P s ≠ 0) :
    classSum sigma (fun x => delta x i) s =
      classMass sigma P s *
        classMean sigma P (fun x => delta x i / P x) s := by
  rw [classMean_mass sigma P (fun x => delta x i / P x) s hm]
  unfold classSum
  apply Finset.sum_congr rfl
  intro x hx
  have he : P x * (delta x i / P x) = delta x i := by field_simp [hP x]
  simp only [he]

/- Paper statements 329 (full), 339 (partial). -/
theorem classReader_setting_force (sigma : X → S) (delta : X → I → ℝ)
    (effectiveDerivative : S → I → J → ℝ) [Fintype I] :
    (fun j => ∑ x, ∑ i, delta x i * effectiveDerivative (sigma x) i j) =
      fun j => ∑ s, ∑ i, classSum sigma (fun x => delta x i) s *
        effectiveDerivative s i j := by
  funext j
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ s, classSum sigma (fun x => delta x i) s *
        effectiveDerivative s i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact classSum_mul_right sigma (fun x => delta x i)
        (fun s => effectiveDerivative s i j)
    _ = _ := Finset.sum_comm

-- Conditional independence of the independently defined class from a role.
-- The formula without division also handles a role value of zero mass.

def ClassIndependentRole (sigma : X → S) (role : X → U) (w : X → ℝ) : Prop :=
  ∀ (phi : S → ℝ) u, classSum role (fun x => w x * phi (sigma x)) u =
    classMass role w u * ∑ x, w x * phi (sigma x)

/- Paper statement 339 (partial). -/
theorem centered_class_role_zero (sigma : X → S) (role : X → U)
    (w : X → ℝ) (D : S → I → ℝ)
    (h : ClassIndependentRole sigma role w) (hw : ∑ x, w x = 1)
    (u : U) (i : I) :
    classSum role (fun x => w x *
      (D (sigma x) i - ∑ y, w y * D (sigma y) i)) u = 0 := by
  let dbar := ∑ y, w y * D (sigma y) i
  have he : (∑ x, w x * (D (sigma x) i - dbar)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    change dbar - dbar = 0
    ring
  exact (h (fun s => D s i - dbar) u).trans (by rw [he,mul_zero])

-- Verify exact equivalence with the conditional expectation form on each
-- positive-mass reached role. A reached finite role has positive mass here.

/- Paper statement 339 (partial). -/
theorem independent_role_iff_conditional (sigma : X → S) (role : X → U)
    (w : X → ℝ) (hm : ∀ u, classMass role w u ≠ 0) :
    ClassIndependentRole sigma role w ↔
      ∀ (phi : S → ℝ) u,
        classMean role w (fun x => phi (sigma x)) u =
          ∑ x, w x * phi (sigma x) := by
  constructor
  · intro h phi u
    unfold classMean
    rw [h phi u]
    field_simp [hm u]
  · intro h phi u
    have he := classMean_mass role w (fun x => phi (sigma x)) u (hm u)
    rw [h phi u] at he
    exact he.symm

/- Paper statement 339 (partial). -/
theorem class_signal_zero_of_equal_means (sigma : X → S) (w : X → ℝ)
    (d : X → I → ℝ) (a : X → J → ℝ)
    (hm : ∀ s, classMass sigma w s ≠ 0)
    (hw : ∑ x, w x = 1) (c : J → ℝ)
    (hmean : ∀ s j, classMean sigma w (fun x => a x j) s = c j) :
    ∀ i j, (∑ s, classMass sigma w s *
      (classMean sigma w (fun x => d x i) s - ∑ x, w x * d x i) *
      (classMean sigma w (fun x => a x j) s - ∑ x, w x * a x j)) = 0 := by
  intro i j
  have hglobal : ∑ x, w x * a x j = c j := by
    rw [← classMean_total sigma w (fun x => a x j) hm]
    simp_rw [hmean]
    rw [← Finset.sum_mul, classMass_total sigma w, hw, one_mul]
  simp [hmean,hglobal]

end Zone

end

end LTIntRelease.LTInt.P05

