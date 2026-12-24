/- Shared formal support for the paper results.
In the paper: Section 1.6.
Related paper statements: Definition 88, Theorem 89, Theorem 90. -/
import LTIntRelease.Support.LTabs.A10.Joint

namespace LTIntRelease.LTabs.A10
open MeasureTheory Set
open Classical
open scoped BigOperators ENNReal
open LTIntRelease.Literature.ModernCausal.Stochastic
noncomputable section

local instance pathsPathFintype {A : Type*} [Fintype A] (n : ℕ) : Fintype (Path A n) :=
  pathFintype A n

def histMass {A : Type*} (k : Kernel A) : List A → List A → ℝ
  | _, [] => 1
  | h, a :: w => k h a * histMass k (h ++ [a]) w

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem histMass_append {A : Type*} (k : Kernel A)
    (h u v : List A) :
    histMass k h (u ++ v) = histMass k h u * histMass k (h ++ u) v := by
  induction u generalizing h with
  | nil => simp [histMass]
  | cons a u ih =>
    simp only [List.cons_append, histMass, ih]
    rw [show h ++ a :: u = (h ++ [a]) ++ u by simp]
    ring

theorem histMass_snoc {A : Type*} (k : Kernel A)
    (h u : List A) (a : A) :
    histMass k h (u ++ [a]) = histMass k h u * k (h ++ u) a := by
  rw [histMass_append]
  simp [histMass]

def pathList {A : Type*} : (n : ℕ) → Path A n → List A
  | 0, _ => []
  | n+1, x => x.1 :: pathList n x.2

theorem pathList_length {A : Type*} (n : ℕ) (x : Path A n) :
    (pathList n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pathList, ih]

theorem pathMass_histMass {A : Type*} (k : Kernel A)
    (n : ℕ) (h : List A) (x : Path A n) :
    pathMass k n h x = histMass k h (pathList n x) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change k h x.1 * pathMass k n (h ++ [x.1]) x.2 =
      k h x.1 * histMass k (h ++ [x.1]) (pathList n x.2)
    rw [ih]

theorem histMass_nonneg {A : Type*} [Fintype A]
    (k : Kernel A) (hk : NormalKernel k) (h u : List A) :
    0 ≤ histMass k h u := by
  induction u generalizing h with
  | nil => simp [histMass]
  | cons a u ih => exact mul_nonneg ((hk h).1 a) (ih _)

theorem histMass_le_one {A : Type*} [Fintype A]
    (k : Kernel A) (hk : NormalKernel k) (h u : List A) :
    histMass k h u ≤ 1 := by
  induction u generalizing h with
  | nil => simp [histMass]
  | cons a u ih =>
    change k h a * histMass k (h ++ [a]) u ≤ 1
    calc
      _ ≤ k h a * 1 := mul_le_mul_of_nonneg_left (ih _) ((hk h).1 a)
      _ ≤ 1 := by simpa using normalized_le_one (k h) (hk h) a

/- Paper: Theorem 89 "Joint measure of a finite autoregression" (Section 1.6). -/
theorem prefix_extension_sum {A : Type*} [Fintype A] (k : Kernel A)
    (hk : NormalKernel k) (h u : List A) (n : ℕ) :
    (∑ v : Path A n, histMass k h (u ++ pathList n v)) = histMass k h u := by
  classical
  simp_rw [histMass_append, ← pathMass_histMass]
  rw [← Finset.mul_sum, (pathMass_normalized k hk n (h ++ u)).2, mul_one]

theorem histMass_measurable {Z A : Type*} [MeasurableSpace Z]
    (k : Z → Kernel A) (hm : ∀ h a, Measurable (fun z => k z h a))
    (h u : List A) : Measurable (fun z => histMass (k z) h u) := by
  induction u generalizing h with
  | nil => exact measurable_const
  | cons a u ih => exact (hm h a).mul (ih (h ++ [a]))

theorem pathMass_measurable {Z A : Type*} [MeasurableSpace Z]
    (k : Z → Kernel A) (hm : ∀ h a, Measurable (fun z => k z h a))
    (n : ℕ) (h : List A) (x : Path A n) :
    Measurable (fun z => pathMass (k z) n h x) := by
  simp_rw [pathMass_histMass]
  exact histMass_measurable k hm h (pathList n x)

section MixturePath
variable {Z A : Type*} [MeasurableSpace Z] [Fintype A]
variable (μ : Measure Z) [IsProbabilityMeasure μ]
variable (k : Z → Kernel A) (hk : ∀ z, NormalKernel (k z))
variable (hm : ∀ h a, Measurable (fun z => k z h a))

def prefixWeight (h : List A) (z : Z) : ℝ := histMass (k z) [] h

/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
def prefixProb (h : List A) : ℝ := ∫ z, prefixWeight k h z ∂μ

include hk hm in
theorem prefix_integrable (h : List A) :
    Integrable (prefixWeight k h) μ := by
  apply bounded_integrable μ _ (histMass_measurable k hm [] h) 1
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (histMass_nonneg (k z) (hk z) [] h)]
  exact histMass_le_one (k z) (hk z) [] h

include hk in
theorem prefix_nonneg (h : List A) : 0 ≤ prefixProb μ k h :=
  integral_nonneg (fun z => histMass_nonneg (k z) (hk z) [] h)

theorem prefix_empty : prefixProb μ k [] = 1 := by
  simp [prefixProb, prefixWeight, histMass]

theorem prefix_snoc (h : List A) (a : A) :
    prefixProb μ k (h ++ [a]) =
      ∫ z, prefixWeight k h z * k z h a ∂μ := by
  unfold prefixProb prefixWeight
  simp_rw [histMass_snoc, List.nil_append]

include hk hm in
theorem prefix_children (h : List A) :
    (∑ a, prefixProb μ k (h ++ [a])) = prefixProb μ k h := by
  classical
  unfold prefixProb
  rw [← integral_finset_sum Finset.univ
    (fun a _ => prefix_integrable μ k hk hm (h ++ [a]))]
  apply integral_congr_ae
  exact ae_of_all μ (fun z => by
    simp only [prefixWeight, histMass_snoc, List.nil_append, ← Finset.mul_sum, (hk z h).2, mul_one])

include hk hm in
theorem prefix_child_le (h : List A) (a : A) :
    prefixProb μ k (h ++ [a]) ≤ prefixProb μ k h := by
  classical
  calc
    _ ≤ ∑ b, prefixProb μ k (h ++ [b]) :=
      Finset.single_le_sum (fun b _ => prefix_nonneg μ k hk (h ++ [b])) (Finset.mem_univ a)
    _ = _ := prefix_children μ k hk hm h

include hk hm in
theorem prefix_zero_children (h : List A) (hh : prefixProb μ k h = 0)
    (a : A) : prefixProb μ k (h ++ [a]) = 0 :=
  le_antisymm (hh ▸ prefix_child_le μ k hk hm h a) (prefix_nonneg μ k hk _)

/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
def marginalKernel (fallback : Kernel A) : Kernel A := fun h a =>
  if prefixProb μ k h = 0 then fallback h a
  else prefixProb μ k (h ++ [a]) / prefixProb μ k h

include hk hm in
theorem marginal_normalized (fallback : Kernel A) (hf : NormalKernel fallback) :
    NormalKernel (marginalKernel μ k fallback) := by
  intro h
  by_cases hz : prefixProb μ k h = 0
  · have he : marginalKernel μ k fallback h = fallback h :=
      funext fun a => by simp [marginalKernel, hz]
    rw [he]
    exact hf h
  · have hp : 0 < prefixProb μ k h :=
      lt_of_le_of_ne (prefix_nonneg μ k hk h) (Ne.symm hz)
    constructor
    · intro a
      simp only [marginalKernel, if_neg hz]
      exact div_nonneg (prefix_nonneg μ k hk _) hp.le
    · simp only [marginalKernel, if_neg hz, ← Finset.sum_div, prefix_children μ k hk hm h, div_self hz]

include hk hm in
theorem marginal_snoc (fallback : Kernel A) (h : List A) (a : A) :
    prefixProb μ k h * marginalKernel μ k fallback h a =
      prefixProb μ k (h ++ [a]) := by
  by_cases hz : prefixProb μ k h = 0
  · simp [marginalKernel, hz, prefix_zero_children μ k hk hm h hz a]
  · simp only [marginalKernel, if_neg hz]
    field_simp [hz]

include hk hm in
theorem marginal_histMass (fallback : Kernel A) (u : List A) :
    histMass (marginalKernel μ k fallback) [] u = prefixProb μ k u := by
  induction u using List.reverseRecOn with
  | nil => simp [histMass, prefix_empty μ k]
  | append_singleton u a ih =>
    rw [histMass_snoc, List.nil_append, ih, marginal_snoc μ k hk hm]

/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
def posterior (h : List A) : Measure Z :=
  (ENNReal.ofReal (prefixProb μ k h))⁻¹ •
    μ.withDensity (fun z => ENNReal.ofReal (prefixWeight k h z))

/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
theorem posterior_apply (h : List A) (U : Set Z) (hU : MeasurableSet U) :
    posterior μ k h U = (ENNReal.ofReal (prefixProb μ k h))⁻¹ *
      ∫⁻ z in U, ENNReal.ofReal (prefixWeight k h z) ∂μ := by
  simp [posterior, Measure.smul_apply, withDensity_apply _ hU, smul_eq_mul]

include hk hm in
/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
theorem posterior_probability (h : List A) (hh : 0 < prefixProb μ k h) :
    IsProbabilityMeasure (posterior μ k h) := by
  constructor
  rw [posterior_apply μ k h Set.univ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (prefix_integrable μ k hk hm h)
    (ae_of_all μ (fun z => histMass_nonneg (k z) (hk z) [] h))]
  change (ENNReal.ofReal (prefixProb μ k h))⁻¹ * ENNReal.ofReal (prefixProb μ k h) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top

include hk hm in
/- Paper: Theorem 90 "Conditional law after a prefix is observed" (Section 1.6). -/
theorem posterior_transition (h : List A) (a : A) (hh : 0 < prefixProb μ k h)
    (fallback : Kernel A) :
    (∫⁻ z, ENNReal.ofReal (k z h a) ∂posterior μ k h) =
      ENNReal.ofReal (marginalKernel μ k fallback h a) := by
  unfold posterior
  rw [lintegral_smul_measure]
  rw [lintegral_withDensity_eq_lintegral_mul μ
      (show Measurable (fun z => ENNReal.ofReal (prefixWeight k h z)) from
        (histMass_measurable k hm [] h).ennreal_ofReal) ((hm h a).ennreal_ofReal)]
  simp only [Pi.mul_apply, smul_eq_mul]
  have hm' : ∀ z, ENNReal.ofReal (prefixWeight k h z) * ENNReal.ofReal (k z h a) =
      ENNReal.ofReal (prefixWeight k (h ++ [a]) z) := by
    intro z
    simp only [prefixWeight]
    rw [← ENNReal.ofReal_mul (histMass_nonneg (k z) (hk z) [] h)]
    simp [histMass_snoc]
  simp_rw [hm']
  rw [← ofReal_integral_eq_lintegral_ofReal (prefix_integrable μ k hk hm _)
    (ae_of_all μ (fun z => histMass_nonneg (k z) (hk z) [] _))]
  change (ENNReal.ofReal (prefixProb μ k h))⁻¹ * ENNReal.ofReal (prefixProb μ k (h ++ [a])) = _
  rw [marginalKernel, if_neg hh.ne', ENNReal.ofReal_div_of_pos hh, div_eq_mul_inv, mul_comm]

end MixturePath

/- Paper: Definition 88 "Finite generation protocol" (Section 1.6). -/
def padKernel {Z A : Type*} (active : Z → List (Option A) → Prop)
    (k : Z → Kernel (Option A)) : Z → Kernel (Option A) := by
  classical
  exact fun z h a => if active z h then k z h a else if a = none then 1 else 0

/- Paper: Definition 88 "Finite generation protocol" (Section 1.6). -/
theorem pad_normalized {Z A : Type*} [Fintype A]
    (active : Z → List (Option A) → Prop) (k : Z → Kernel (Option A))
    (hk : ∀ z, NormalKernel (k z)) (z : Z) : NormalKernel (padKernel active k z) := by
  classical
  intro h
  by_cases ha : active z h
  · have he : padKernel active k z h = k z h :=
      funext fun a => by simp [padKernel, ha]
    rw [he]
    exact hk z h
  · constructor
    · intro a
      by_cases he : a = none <;> simp [padKernel, ha, he]
    · simp [padKernel, ha]

theorem pad_after_stop {Z A : Type*} (active : Z → List (Option A) → Prop)
    (k : Z → Kernel (Option A)) (z : Z) (h : List (Option A))
    (hs : ¬ active z h) (a : Option A) :
    padKernel active k z h a = if a = none then 1 else 0 := by
  classical
  simp [padKernel, hs]

end
end LTIntRelease.LTabs.A10
