/- Formation and reuse of semantic structures.
In the paper: Section 6.4.
Related paper statements: Definition 607. -/
import LTIntRelease.Chapter06.Core.WeightedHilbert
import LTIntRelease.Chapter04.Core.OperationalTransfer

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

section ConditionalAlgebra
variable {X S H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [AddCommGroup H] [Module ℝ H]

def classAverage (sigma : X → S) (mu : X → ℝ) (f : X → H) (s : S) : H :=
  (classMass sigma mu s)⁻¹ • classSum sigma (fun x => mu x • f x) s

theorem classAverage_mass (sigma : X → S) (mu : X → ℝ)
    (f : X → H) (s : S) (hm : classMass sigma mu s ≠ 0) :
    classMass sigma mu s • classAverage sigma mu f s =
      classSum sigma (fun x => mu x • f x) s := by
  unfold classAverage
  rw [smul_smul,mul_inv_cancel₀ hm,one_smul]

theorem average_over_classes (sigma : X → S) (mu : X → ℝ)
    (f : X → H) (hm : ∀ s, classMass sigma mu s ≠ 0) :
    weightedMean (classMass sigma mu) (classAverage sigma mu f) =
      weightedMean mu f := by
  unfold weightedMean
  simp_rw [classAverage_mass sigma mu f _ (hm _)]
  exact classSum_total sigma _

theorem classAverage_class_function (sigma : X → S) (mu : X → ℝ)
    (f : S → H) (s : S) (hm : classMass sigma mu s ≠ 0) :
    classAverage sigma mu (fun x => f (sigma x)) s = f s := by
  have H : classSum sigma (fun x => mu x • f (sigma x)) s =
      classMass sigma mu s • f s := by
    unfold classMass classSum
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxs : sigma x = s <;> simp [hxs]
  rw [classAverage,H,smul_smul,inv_mul_cancel₀ hm,one_smul]

end ConditionalAlgebra

section Conditional
variable {X S H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Jensen on each genuine fiber; the class mass on the left is not assumed
-- equal to the mass of some unrelated diagnostic distribution.
theorem conditional_average_contraction (sigma : X → S) (mu : X → ℝ)
    (f : X → H) (hmu : ∀ x, 0 ≤ mu x)
    (hm : ∀ s, 0 < classMass sigma mu s) :
    weightedRMS (classMass sigma mu) (classAverage sigma mu f) ≤
      weightedRMS mu f := by
  have hp : ∀ s, 0 ≤ classMass sigma mu s := fun s => (hm s).le
  have hf : ∀ s, classMass sigma mu s * ‖classAverage sigma mu f s‖^2 ≤
      classSum sigma (fun x => mu x * ‖f x‖^2) s := by
    intro s
    let w : X → ℝ := fun x => if sigma x = s then mu x / classMass sigma mu s else 0
    have hw : ∀ x, 0 ≤ w x := by
      intro x
      by_cases hxs : sigma x = s <;> simp [w,hxs,div_nonneg,hmu x,(hm s).le]
    have hw1 : ∑ x, w x = 1 := by
      have he : (∑ x, w x) = classMass sigma mu s / classMass sigma mu s := by
        unfold classMass classSum
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hxs : sigma x = s <;> simp [w,hxs,classMass,classSum]
      rw [he,div_self (hm s).ne']
    have havg : weightedMean w f = classAverage sigma mu f s := by
      unfold weightedMean classAverage classSum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hxs : sigma x = s
      · simp [w,hxs,div_eq_mul_inv,smul_smul,mul_comm]
      · simp [w,hxs]
    have H := weighted_mean_jensen_sq w hw hw1 f
    rw [havg,weightedRMS_sq w f hw] at H
    apply le_trans (mul_le_mul_of_nonneg_left H (hp s))
    apply le_of_eq
    rw [Finset.mul_sum]
    unfold classSum
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxs : sigma x = s
    · simp only [w,hxs,if_true]
      field_simp [(hm s).ne']
    · simp [w,hxs]
  have H : weightedRMS (classMass sigma mu) (classAverage sigma mu f)^2 ≤
      weightedRMS mu f^2 := by
    rw [weightedRMS_sq _ _ hp,weightedRMS_sq _ _ hmu]
    calc
      _ ≤ ∑ s, classSum sigma (fun x => mu x * ‖f x‖^2) s :=
        Finset.sum_le_sum (fun s _ => hf s)
      _ = _ := classSum_total sigma _
  nlinarith [weightedRMS_nonneg (classMass sigma mu) (classAverage sigma mu f),
    weightedRMS_nonneg mu f]

end Conditional

section ActualMixed
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- This records the actual full early boundary, not merely a value extracted
-- by a probe. The same Comp is used on the natural and every mixed state.
-- Domain membership is explicit; values outside D never enter the theorem.
/- Paper: Definition 607 "Early boundary and record of the value" (Section 6.4). -/
structure MarkedMix (sigma : X → S) where
  z0 : E
  value : Option S → E
  residual : X → E
  actual : X → E
  neutral : value none = 0
  natural_eq : ∀ x, actual x = z0 + value (some (sigma x)) + residual x
  D : Set (E × C)
  valid : ∀ t x c, (z0 + value t + residual x,c) ∈ D
  comp : D → H

def mixedResponse {sigma : X → S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (t : Option S) (x : X) (c : C) : H :=
  M.comp ⟨(M.z0+M.value t+M.residual x,c),M.valid t x c⟩

def naturalResponse {sigma : X → S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (x : X) (c : C) : H :=
  M.comp ⟨(M.actual x,c),by rw [M.natural_eq x]; exact M.valid _ x c⟩

/- Paper: Definition 607 "Early boundary and record of the value" (Section 6.4). -/
theorem mixed_natural_diagonal {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (x : X) (c : C) :
    mixedResponse M (some (sigma x)) x c = naturalResponse M x c := by
  unfold mixedResponse naturalResponse
  congr 1
  apply Subtype.ext
  simp [M.natural_eq x]

theorem mixed_equal_values {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (t t' : Option S)
    (he : M.value t = M.value t') :
    mixedResponse M t = mixedResponse M t' := by
  funext x c
  unfold mixedResponse
  congr 1
  apply Subtype.ext
  simp [he]

-- Context centering and exact weighted context Hilbert type.
def contextCentered (nu : C → ℝ) (f : C → H) :
    PiLp 2 (fun _ : C => H) := weightedL2 nu (weightedCenter nu f)

-- Keep the whole context table, not one scalar statistic.
def observedMixed {sigma : X → S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (nu : C → ℝ) (t : Option S) (x : X) :
    PiLp 2 (fun _ : C => H) :=
  contextCentered nu (mixedResponse M t x)

def classResponse {sigma : X → S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (t : Option S) (s : S) :
    PiLp 2 (fun _ : C => H) :=
  classAverage sigma mu (observedMixed M nu t) s

def meanResponse {sigma : X → S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (t : Option S) :
    PiLp 2 (fun _ : C => H) :=
  weightedMean mu (observedMixed M nu t)

theorem mean_response_by_classes {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (t : Option S)
    (hm : ∀ s, classMass sigma mu s ≠ 0) :
    weightedMean (classMass sigma mu) (classResponse M mu nu t) =
      meanResponse M mu nu t :=
  average_over_classes sigma mu (observedMixed M nu t) hm

-- Natural diagonal conditional expectation equals m(s,s). This is the
-- actual table, not a selected donor-specific redefinition.
/- Paper: Definition 607 "Early boundary and record of the value" (Section 6.4). -/
theorem natural_class_diagonal {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (s : S) :
    classAverage sigma mu (fun x => contextCentered nu (naturalResponse M x)) s =
      classResponse M mu nu (some s) s := by
  unfold classAverage classResponse observedMixed classSum
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x = s
  · simp only [he,if_true]
    congr 1
    apply congrArg (contextCentered nu)
    funext c
    rw [← mixed_natural_diagonal M x c,he]
  · simp [he]

end ActualMixed
end
end LTIntRelease.LTInt.P05
