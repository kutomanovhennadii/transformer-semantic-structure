/- Formation and reuse of semantic structures.
In the paper: Sections 6.5, 7.2.
Related paper statements: Definition 617, Theorem 621, Proposition 690. -/
import LTIntRelease.Chapter06.Core.ReuseBounds

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
section Actual
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem classAverage_sub (sigma : X → S) (mu : X → ℝ)
    (f g : X → H) (s : S) :
    classAverage sigma mu (fun x => f x-g x) s =
      classAverage sigma mu f s-classAverage sigma mu g s := by
  unfold classAverage classSum
  rw [← smul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s <;> simp [he,smul_sub]

theorem contextCentered_sub (nu : C → ℝ) (f g : C → H) :
    contextCentered nu (fun c => f c-g c) =
      contextCentered nu f-contextCentered nu g := by
  unfold contextCentered
  rw [← weightedL2_sub]
  congr 1
  funext c
  rw [weightedL2_apply, weightedL2_apply, weighted_center_sub]

-- Actual natural target is independently defined as f(S(x),c).
-- Two orthogonal contractions transfer its error to the natural diagonal.
theorem natural_diagonal_error {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (f : S → C → H)
    (hmu : ∀ x, 0 ≤ mu x) (hnu : ∀ c, 0 ≤ nu c)
    (hnu1 : ∑ c,nu c=1) (hm : ∀ s, 0 < classMass sigma mu s) :
    weightedRMS (classMass sigma mu)
      (fun s => classResponse M mu nu (some s) s-contextCentered nu (f s)) ≤
      weightedRMS mu (fun x => weightedL2 nu
        (fun c => naturalResponse M x c-f (sigma x) c)) := by
  let g := fun x => contextCentered nu
    (fun c => naturalResponse M x c-f (sigma x) c)
  have H := conditional_average_contraction sigma mu g hmu hm
  have he : (fun s => classAverage sigma mu g s) =
      fun s => classResponse M mu nu (some s) s-contextCentered nu (f s) := by
    funext s
    dsimp [g]
    simp_rw [contextCentered_sub]
    rw [classAverage_sub,natural_class_diagonal M mu nu s]
    rw [classAverage_class_function sigma mu (fun t => contextCentered nu (f t))
      s (hm s).ne']
  change classAverage sigma mu g = _ at he
  rw [he] at H
  apply H.trans
  apply weightedRMS_sq_mono mu hmu
  intro x
  exact weighted_center_contraction nu hnu hnu1
    (fun c => naturalResponse M x c-f (sigma x) c)

-- The exact weighted class and context representation of QO and QṼ.
-- Both have the same class and context measure; no projection is chosen
-- from the resulting desired causal sign.
def actualClassTable {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (t s : S) :
    PiLp 2 (fun _ : C => H) := classResponse M mu nu (some t) s

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem actual_sc1_value_error {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ)
    (hmu1 : ∑ x, mu x=1) (hm : ∀ s,0<classMass sigma mu s) :
    weightedRMS (classMass sigma mu)
      (fun s => weightedCenter (classMass sigma mu)
          (classAverage sigma mu (fun x => contextCentered nu (naturalResponse M x))) s -
        weightedCenter (classMass sigma mu) (fun t => meanResponse M mu nu (some t)) s) ≤
      regenerationHat (classMass sigma mu) (actualClassTable M mu nu) := by
  have hp1 : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  have hn : (classAverage sigma mu (fun x => contextCentered nu (naturalResponse M x))) =
      fun s => actualClassTable M mu nu s s := by
    funext s
    exact natural_class_diagonal M mu nu s
  have hv : (fun t => meanResponse M mu nu (some t)) =
      rowMean (classMass sigma mu) (actualClassTable M mu nu) := by
    funext t
    exact (mean_response_by_classes M mu nu (some t) (fun s => (hm s).ne')).symm
  rw [hn,hv]
  exact value_content_error (classMass sigma mu) hm hp1 (actualClassTable M mu nu)

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5);
   Proposition 690 "Transfer of a donor record" (Section 7.2). -/
theorem actual_sc1_swap_bounds {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (f : S → C → H)
    (hmu : ∀ x, 0 ≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s) :
    regenerationBar (classMass sigma mu) (actualClassTable M mu nu) ≤
      swapRMS (classMass sigma mu) (actualClassTable M mu nu)
        (fun s => contextCentered nu (f s)) ∧
    swapRMS (classMass sigma mu) (actualClassTable M mu nu)
        (fun s => contextCentered nu (f s)) ≤
      regenerationBar (classMass sigma mu) (actualClassTable M mu nu) +
      regenerationHat (classMass sigma mu) (actualClassTable M mu nu) +
      weightedRMS mu (fun x => weightedL2 nu
        (fun c => naturalResponse M x c-f (sigma x) c)) := by
  have hp1 : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  refine ⟨swap_variance_lower _ hm hp1 _ _,?_⟩
  exact (swap_error_upper _ hm hp1 _ _).trans
    (add_le_add_left (natural_diagonal_error M mu nu f hmu hnu hnu1 hm) _)

-- Same Comp, same θ, same remaining arguments: distinct mean responses
-- really require distinct value vectors, not just distinct external labels.
/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem value_code_separation {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (s t : S)
    (h : meanResponse M mu nu (some s) ≠ meanResponse M mu nu (some t)) :
    M.value (some s) ≠ M.value (some t) := by
  intro he
  have H := mixed_equal_values M (some s) (some t) he
  apply h
  unfold meanResponse observedMixed
  rw [H]

-- Neutral (none) is retained in the family, not dropped from the maximum.
/- Paper: Definition 617 "Repeated recognition" (Section 6.5). -/
def actualRegeneration {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (t : Option S) : ℝ :=
  weightedRMS (classMass sigma mu)
    (weightedCenter (classMass sigma mu) (classResponse M mu nu t))

theorem natural_regeneration_eq {sigma : X → S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X → ℝ) (nu : C → ℝ) (t : S) :
    actualRegeneration M mu nu (some t) =
      rowRegeneration (classMass sigma mu) (actualClassTable M mu nu) t := rfl

end Actual
end
end LTIntRelease.LTInt.P05
