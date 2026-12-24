/- Formation and reuse of semantic structures.
In the paper: Sections 6.5, 6.6.
Related paper statements: Definition 617, Lemma 620, Theorem 621, Theorem 623, Corollary 627. -/
import LTIntRelease.Chapter06.Core.ProjectionBridge

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section

section ActualContent
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev ContentSpace (S C H : Type*) :=
  PiLp 2 (fun _ : S=>PiLp 2 (fun _ : C=>H))

-- All three vectors live in one and the same weighted Hilbert space.
-- No separate fitted projection for the natural and counterfactual cases.
def naturalContent {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) : ContentSpace S C H :=
  weightedL2 (classMass sigma mu) (weightedCenter (classMass sigma mu)
    (classAverage sigma mu (fun x=>contextCentered nu (naturalResponse M x))))

/- Paper: Definition 617 "Repeated recognition" (Section 6.5). -/
def valueContent {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) : ContentSpace S C H :=
  weightedL2 (classMass sigma mu) (weightedCenter (classMass sigma mu)
    (fun s=>meanResponse M mu nu (some s)))

def fixedContent {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (t : Option S) : ContentSpace S C H :=
  weightedL2 (classMass sigma mu) (weightedCenter (classMass sigma mu)
    (classResponse M mu nu t))

def targetContent (pi : S→ℝ) (nu : C→ℝ) (f : S→C→H) : ContentSpace S C H :=
  weightedL2 pi (weightedCenter pi (fun s=>contextCentered nu (f s)))

def naturalError {sigma : X→S} (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H) : ℝ :=
  weightedRMS mu (fun x=>weightedL2 nu
    (fun c=>naturalResponse M x c-f (sigma x) c))

theorem fixedContent_norm {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (t : Option S) :
    ‖fixedContent M mu nu t‖=actualRegeneration M mu nu t := rfl

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5);
   Theorem 623 "Reading in a natural act" (Section 6.6). -/
theorem actual_sc1_content_norm {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) :
    ‖naturalContent M mu nu-valueContent M mu nu‖≤
      regenerationHat (classMass sigma mu) (actualClassTable M mu nu) := by
  unfold naturalContent valueContent
  rw [← weightedL2_sub]
  exact actual_sc1_value_error M mu nu hmu1 hm

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem natural_target_projection_error {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s) :
    ‖naturalContent M mu nu-targetContent (classMass sigma mu) nu f‖≤
      naturalError M mu nu f := by
  let pi := classMass sigma mu
  let d := fun s=>classAverage sigma mu
    (fun x=>contextCentered nu (naturalResponse M x)) s-contextCentered nu (f s)
  have hp1 : ∑ s,pi s=1 := by
    dsimp [pi]
    rw [classMass_total sigma mu,hmu1]
  have he : naturalContent M mu nu-targetContent pi nu f =
      weightedL2 pi (weightedCenter pi d) := by
    unfold naturalContent targetContent
    rw [← weightedL2_sub]
    apply congrArg (weightedL2 pi)
    funext s
    exact (weighted_center_sub pi
      (classAverage sigma mu (fun x=>contextCentered nu (naturalResponse M x)))
      (fun s=>contextCentered nu (f s)) s).symm
  rw [he]
  apply (weighted_center_contraction pi (fun s=>(hm s).le) hp1 d).trans
  have hdiag : d=(fun s=>classResponse M mu nu (some s) s-contextCentered nu (f s)) := by
    funext s
    dsimp [d]
    rw [natural_class_diagonal]
  rw [hdiag]
  exact natural_diagonal_error M mu nu f hmu hnu hnu1 hm

/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5). -/
theorem actual_constructor_response_error {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s) :
    weightedRMS (classMass sigma mu)
      (fun s=>meanResponse M mu nu (some s)-contextCentered nu (f s))≤
      regenerationHat (classMass sigma mu) (actualClassTable M mu nu)+
      naturalError M mu nu f := by
  have hp1 : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  have he : (fun s=>meanResponse M mu nu (some s)) =
      rowMean (classMass sigma mu) (actualClassTable M mu nu) := by
    funext s
    exact (mean_response_by_classes M mu nu (some s) (fun t=>(hm t).ne')).symm
  simp_rw [show ∀ s, meanResponse M mu nu (some s) = rowMean (classMass sigma mu) (actualClassTable M mu nu) s from congrFun he]
  exact (class_constructor_error _ hm hp1 (actualClassTable M mu nu) (fun s => contextCentered nu (f s))).trans
    (add_le_add_left (natural_diagonal_error M mu nu f hmu hnu hnu1 hm) _)

-- Absence of an actual marked path yields the hypothesis hfixed
-- via non_descendant_fixed. A bypass may have arbitrarily large natural Q.
theorem bypass_mixed_eq_natural {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (hfixed : ∀ t t' x c,mixedResponse M t x c=mixedResponse M t' x c)
    (t : Option S) (x : X) (c : C) :
    mixedResponse M t x c=naturalResponse M x c := by
  rw [← mixed_natural_diagonal M x c]
  exact hfixed t (some (sigma x)) x c

theorem bypass_fixed_content_eq {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ)
    (hfixed : ∀ t t' x c,mixedResponse M t x c=mixedResponse M t' x c)
    (t : Option S) :
    fixedContent M mu nu t=naturalContent M mu nu := by
  unfold fixedContent naturalContent classResponse observedMixed
  have he : (fun x=>contextCentered nu (mixedResponse M t x)) =
      fun x=>contextCentered nu (naturalResponse M x) := by
    funext x
    apply congrArg (contextCentered nu)
    funext c
    exact bypass_mixed_eq_natural M hfixed t x c
  rw [he]

/- Paper: Lemma 620 "Bypass" (Section 6.5). -/
theorem bypass_value_content_zero {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu1 : ∑ x,mu x=1)
    (hfixed : ∀ t t' x c,mixedResponse M t x c=mixedResponse M t' x c) :
    valueContent M mu nu=0 := by
  have he : (fun s=>meanResponse M mu nu (some s)) =
      fun _ : S=>meanResponse M mu nu none := by
    funext s
    unfold meanResponse observedMixed
    congr 1
    funext x
    apply congrArg (contextCentered nu)
    funext c
    exact hfixed (some s) none x c
  have hp1 : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  unfold valueContent
  rw [he,fixed_value_constant_response _ hp1]
  ext s c
  simp [weightedL2_apply]

-- Quantitative part: both deletion and value-following are
-- positive at the same natural event, on the same projected output.
-- The separate nonaffinity and graph-parent lemmas provide the structural
-- conclusions at that actual event; no other event is substituted.
/- Paper: Theorem 621 "Decomposition and test by substitution" (Section 6.5);
   Theorem 623 "Reading in a natural act" (Section 6.6). -/
theorem local_same_act_scores {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (h0 : actualRegeneration M mu nu none<‖naturalContent M mu nu‖)
    (hv : regenerationHat (classMass sigma mu) (actualClassTable M mu nu)<
      ‖naturalContent M mu nu‖) :
    (¬ ∀ t t' x c,mixedResponse M t x c=mixedResponse M t' x c) ∧
    0<‖naturalContent M mu nu‖-
      ⟪‖naturalContent M mu nu‖⁻¹ • naturalContent M mu nu,
        fixedContent M mu nu none⟫_ℝ ∧
    0<⟪‖naturalContent M mu nu‖⁻¹ • naturalContent M mu nu,
        valueContent M mu nu⟫_ℝ ∧
    0<‖valueContent M mu nu‖ := by
  have ha : 0<‖naturalContent M mu nu‖ := by
    linarith [norm_nonneg (fixedContent M mu nu none),
      fixedContent_norm M mu nu none]
  have he := actual_sc1_content_norm M mu nu hmu1 hm
  have hj := deletion_score_lower (naturalContent M mu nu)
    (fixedContent M mu nu none) ha
  rw [fixedContent_norm M mu nu none] at hj
  refine ⟨?_,by linarith,?_,?_⟩
  · intro hfixed
    have H := congrArg norm (bypass_fixed_content_eq M mu nu hfixed none)
    rw [fixedContent_norm M mu nu none] at H
    linarith
  · linarith [value_score_lower (naturalContent M mu nu) (valueContent M mu nu) ha]
  · linarith [value_norm_lower (naturalContent M mu nu) (valueContent M mu nu)]

-- Exact quantitative consequences of the maximum bound over
-- ALL values including the neutral value. Keep the natural error epsilon.
-- Class separation is a separate theorem; the two last claims require
-- the actual complete graph/first-event proof, not only table norms.
/- Paper: Corollary 627 "Formation from the value" (Section 6.6). -/
theorem sc6_quantitative {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (f : S→C→H) (k : ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hnu : ∀ c,0≤nu c) (hnu1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hk : 0≤k) (hmax : ∀ t,actualRegeneration M mu nu t≤k)
    (ha : 0<‖naturalContent M mu nu‖) :
    let cn := Real.sqrt ((Fintype.card S:ℝ)-1)
    let ep := naturalError M mu nu f
    let aStar := ‖targetContent (classMass sigma mu) nu f‖
    ‖naturalContent M mu nu-valueContent M mu nu‖≤cn*k ∧
    ‖valueContent M mu nu‖≥aStar-ep-cn*k ∧
    ‖naturalContent M mu nu‖-
      ⟪‖naturalContent M mu nu‖⁻¹ • naturalContent M mu nu,
        fixedContent M mu nu none⟫_ℝ≥aStar-ep-k ∧
    weightedRMS (classMass sigma mu)
      (fun s=>meanResponse M mu nu (some s)-contextCentered nu (f s))≤cn*k+ep ∧
    swapRMS (classMass sigma mu) (actualClassTable M mu nu)
      (fun s=>contextCentered nu (f s))≤(1+cn)*k+ep := by
  dsimp only
  have hp1 : ∑ s,classMass sigma mu s=1 := by
    rw [classMass_total sigma mu,hmu1]
  have Hmax := max_regeneration_rms (classMass sigma mu) hm hp1
    (actualClassTable M mu nu) k hk
    (fun s=>by rw [← natural_regeneration_eq M mu nu s]; exact hmax (some s))
  have Hval := (actual_sc1_content_norm M mu nu hmu1 hm).trans Hmax.2
  have Htar := natural_target_projection_error M mu nu f hmu hmu1 hnu hnu1 hm
  have Hnorm := value_norm_lower (targetContent (classMass sigma mu) nu f)
    (naturalContent M mu nu)
  rw [norm_sub_rev] at Hnorm
  have Hscore := deletion_score_lower (naturalContent M mu nu)
    (fixedContent M mu nu none) ha
  rw [fixedContent_norm M mu nu none] at Hscore
  have Hresp := actual_constructor_response_error M mu nu f hmu hmu1 hnu hnu1 hm
  have Hswap := (actual_sc1_swap_bounds M mu nu f hmu hmu1 hnu hnu1 hm).2
  change _≤_+_+naturalError M mu nu f at Hswap
  refine ⟨Hval,?_,?_,?_,?_⟩
  · linarith [value_norm_lower (naturalContent M mu nu) (valueContent M mu nu)]
  · linarith [hmax none]
  · linarith [Hmax.2]
  · linarith [Hmax.1,Hmax.2]

end ActualContent
end
end LTIntRelease.LTInt.P05
