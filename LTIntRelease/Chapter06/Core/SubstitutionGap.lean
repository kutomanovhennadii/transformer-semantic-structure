/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Lemma 647, Theorem 649. -/
import LTIntRelease.Chapter06.Core.AffineSubstitution

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section Remainder

variable {S D C E H : Type*} [Fintype S] [Fintype D] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- The very same affine term has identical norm under the
-- two laws. No requirement that the actual continuation be affine.

theorem substitution_P051 (p : S→ℝ) (q : D→ℝ) (r : S→D→ℝ)
    (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (hq : ∀ d,0≤q d) (hq1 : ∑ d,q d=1)
    (hr : ∀ s d,0≤r s d) (hr1 : ∀ s,∑ d,r s d=1)
    (hn : ∀ c,0≤nu c) (hmix : ∀ d,∑ s,p s*r s d=q d)
    (e : D→E) (heq : weightedMean q e=0)
    (her : ∀ s,weightedMean (r s) e=0)
    (a : S→C→H) (L : C→E→ₗ[ℝ] H)
    (F rho : S→D→C→H)
    (hF : ∀ s d c,F s d c=a s c+L c (e d)+rho s d c)
    (N M : ℝ) (hN : lawRMS p r nu rho≤N)
    (hM : lawRMS p (fun _=>q) nu rho≤M) :
    lawRMS p (fun _=>q) nu F≤lawRMS p r nu F+N+M := by
  let B := fun s d c=>a s c+L c (e d)
  have hFB : F=fun s d c=>B s d c+rho s d c :=
    funext fun s=>funext fun d=>funext fun c=>hF s d c
  have hBF : B=fun s d c=>F s d c+(-rho s d c) := by
    funext s d c
    rw [hF s d c]
    dsimp [B]
    abel
  have hb := affine_law_rms_eq p q r nu hp hp1 hq hq1 hr hr1 hn
    hmix e heq her a L
  change lawRMS p (fun _=>q) nu B=lawRMS p r nu B at hb
  have h1 : lawRMS p (fun _=>q) nu F≤
      lawRMS p (fun _=>q) nu B+lawRMS p (fun _=>q) nu rho := by
    rw [hFB]
    exact lawRMS_triangle _ _ _ _ _
  have h2 : lawRMS p r nu B≤lawRMS p r nu F+lawRMS p r nu rho := by
    rw [hBF]
    have h := lawRMS_triangle p r nu F (fun s d c=>-rho s d c)
    rw [lawRMS_neg p r nu hp hr hn rho] at h
    exact h
  linarith

end Remainder

section PhysicalRemainder

variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def actualAffineRemainder {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (b : C→H) (L : C→E→ₗ[ℝ] H)
    (s : S) (d : residualSupport M.residual) (c : C) : H :=
  actualSubstitutionRead M s d c-
    (b c+L c (M.z0+M.value (some s)+d.val))

-- Exact identification with the natural and mixed squared errors.
-- The same law identities as above apply to the actual remainder table.

theorem actual_remainder_norms {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (b : C→H) (L : C→E→ₗ[ℝ] H)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s) :
    let R := residualIndex M.residual
    let p := classMass sigma mu
    let rho := actualAffineRemainder M b L
    lawRMS p (residualClassLaw mu sigma R) nu rho=
      Real.sqrt (∑ x,mu x*∑ c,nu c*
        ‖naturalResponse M x c-(b c+L c (M.actual x))‖^2) ∧
    lawRMS p (fun _=>residualLaw mu R) nu rho=
      Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
        ‖mixedResponse M (some (sigma y)) x c-
          (b c+L c (M.z0+M.value (some (sigma y))+M.residual x))‖^2) := by
  dsimp only
  let R := residualIndex M.residual
  let p := classMass sigma mu
  let rho := actualAffineRemainder M b L
  let psi := fun s d=>∑ c,nu c*‖rho s d c‖^2
  have hp : ∀ s,0≤p s := fun s=>(hm s).le
  have hr : ∀ s d,0≤residualClassLaw mu sigma R s d :=
    fun s=>residualClassLaw_nonneg mu sigma R hmu s (hm s)
  have hq : ∀ d,0≤residualLaw mu R d := residualLaw_nonneg mu R hmu
  have hd : ∀ s x c,rho s (R x) c=
      mixedResponse M (some s) x c-(b c+L c (M.z0+M.value (some s)+M.residual x)) := by
    intro s x c
    unfold rho actualAffineRemainder
    rw [actualSubstitutionRead_eq M]
    rfl
  constructor
  · rw [← Real.sqrt_sq (lawRMS_nonneg p (residualClassLaw mu sigma R) nu rho)]
    congr 1
    rw [lawRMS_sq _ _ _ hp hr hn]
    have hh := natural_class_residual_loss_law mu sigma R psi (fun s=>(hm s).ne')
    unfold naturalClassResidualLoss at hh
    simp only [weightedMean,smul_eq_mul,psi] at hh
    rw [← hh]
    simp_rw [hd,mixed_natural_diagonal,← M.natural_eq]
  · rw [← Real.sqrt_sq (lawRMS_nonneg p (fun _=>residualLaw mu R) nu rho)]
    congr 1
    rw [lawRMS_sq _ _ _ hp (fun _=>hq) hn]
    have hh := independent_donor_recipient_loss mu sigma R psi (fun s=>(hm s).ne')
    rw [swapped_class_residual_loss_law] at hh
    simp only [weightedMean,smul_eq_mul,psi] at hh
    rw [← hh]
    simp_rw [hd]

end PhysicalRemainder

section Gap

variable {S H : Type*} [Fintype S] [DecidableEq S]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Two distinct class contributions are counted once each. A single
-- common response must pay at least m*d²/2 in squared risk.

theorem two_class_risk_lower (p : S→ℝ) (hp : ∀ s,0≤p s)
    (m d : ℝ) (hm : 0< m) (hmin : ∀ s,m≤p s) (hd : 0≤d)
    (F T : S→H) (s t : S) (hst : s≠t)
    (heq : F s=F t) (hgap : d≤‖T s-T t‖) :
    m*d^2/2≤weightedRMS p (fun u=>F u-T u)^2 := by
  have ht : ‖T s-T t‖≤‖F s-T s‖+‖F t-T t‖ := by
    have he : T s-T t=-(F s-T s)+(F t-T t) := by rw [← heq]; abel
    rw [he]
    simpa only [norm_neg] using norm_add_le (-(F s-T s)) (F t-T t)
  have hs : d^2≤2*(‖F s-T s‖^2+‖F t-T t‖^2) := by
    have hle := hgap.trans ht
    nlinarith [norm_nonneg (F s-T s),norm_nonneg (F t-T t),
      sq_nonneg (‖F s-T s‖-‖F t-T t‖),
      mul_nonneg (sub_nonneg.mpr hle)
        (show 0≤‖F s-T s‖+‖F t-T t‖+d by positivity)]
  have htwo : p s*‖F s-T s‖^2+p t*‖F t-T t‖^2≤
      ∑ u,p u*‖F u-T u‖^2 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({s,t}:Finset S))
      (fun u _ _=>mul_nonneg (hp u) (sq_nonneg _))
      (f:=fun u=>p u*‖F u-T u‖^2)
    simpa [hst] using h
  rw [weightedRMS_sq _ _ hp]
  have h1 := mul_le_mul_of_nonneg_right (hmin s) (sq_nonneg ‖F s-T s‖)
  have h2 := mul_le_mul_of_nonneg_right (hmin t) (sq_nonneg ‖F t-T t‖)
  have h3 := mul_le_mul_of_nonneg_left hs hm.le
  linarith

end Gap

section P6

variable {S D C H : Type*} [Fintype S] [DecidableEq S] [Fintype D] [Fintype C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem product_signature_gap (q : D→ℝ) (nu : C→ℝ)
    (hq : ∀ d,0≤q d) (hq1 : ∑ d,q d=1)
    (f g : C→H) :
    ‖weightedL2 q (fun _=>weightedL2 nu f)-
      weightedL2 q (fun _=>weightedL2 nu g)‖=
      ‖weightedL2 nu (fun c=>f c-g c)‖ := by
  rw [← weightedL2_sub,← weightedL2_sub]
  exact weightedRMS_const q hq hq1 (weightedL2 nu (fun c=>f c-g c))

-- The gap on the whole response, not on a fitted reader or a projection.

theorem substitution_P6 (p : S→ℝ) (q : D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hq : ∀ d,0≤q d) (hq1 : ∑ d,q d=1)
    (m d : ℝ) (hm : 0< m) (hmin : ∀ s,m≤p s) (hd : 0<d)
    (G : S→D→C→H) (target : S→C→H)
    (hgap : ∀ s t,s≠t→d≤‖weightedL2 nu (fun c=>target s c-target t c)‖)
    (hsmall : lawRMS p (fun _=>q) nu (fun s i c=>G s i c-target s c)<
      d*Real.sqrt (m/2)) :
    ∀ s t,s≠t→G s≠G t := by
  intro s t hst he
  let F := fun u=>weightedL2 q (fun i=>weightedL2 nu (G u i))
  let T := fun u=>weightedL2 q (fun _ : D=>weightedL2 nu (target u))
  have hF : F s=F t := by simp [F,he]
  have hT : d≤‖T s-T t‖ := by
    rw [show ‖T s-T t‖=‖weightedL2 nu (fun c=>target s c-target t c)‖ from
      product_signature_gap q nu hq hq1 (target s) (target t)]
    exact hgap s t hst
  have hlow := two_class_risk_lower p hp m d hm hmin hd.le F T s t hst hF hT
  have hnorm : weightedRMS p (fun u=>F u-T u)=
      lawRMS p (fun _=>q) nu (fun u i c=>G u i c-target u c) := by
    unfold F T lawRMS
    simp_rw [← weightedL2_sub]
  rw [hnorm] at hlow
  have hnon := lawRMS_nonneg p (fun _=>q) nu (fun u i c=>G u i c-target u c)
  have hthr : 0<d*Real.sqrt (m/2) :=
    mul_pos hd (Real.sqrt_pos.2 (by positivity))
  have hsq : (d*Real.sqrt (m/2))^2=m*d^2/2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤ m/2)]
    ring
  nlinarith [mul_pos (sub_pos.mpr hsmall)
    (show 0<d*Real.sqrt (m/2)+lawRMS p (fun _=>q) nu
      (fun u i c=>G u i c-target u c) from add_pos_of_pos_of_nonneg hthr hnon)]

end P6

section ActualGap

variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/- Paper: Lemma 647 "Common affine approximation" (Section 6.7);
   Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_P6_value_injective {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hm : ∀ s,0<classMass sigma mu s)
    (m d : ℝ) (hm0 : 0< m) (hmin : ∀ s,m≤classMass sigma mu s)
    (hd : 0<d) (hgap : ∀ s t,s≠t→
      d≤‖weightedL2 nu (fun c=>target s c-target t c)‖)
    (hsmall : Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)<
      d*Real.sqrt (m/2)) :
    Function.Injective (fun s=>M.value (some s)) := by
  obtain ⟨_,hs⟩ := actual_substitution_norms M mu nu target hmu hn hm
  rw [hs] at hsmall
  have hh := substitution_P6 (classMass sigma mu)
    (residualLaw mu (residualIndex M.residual)) nu (fun s=>(hm s).le)
    (residualLaw_nonneg mu (residualIndex M.residual) hmu)
    (residualLaw_total mu (residualIndex M.residual) hmu1)
    m d hm0 hmin hd (actualSubstitutionRead M) target hgap hsmall
  intro s t heq
  by_contra hst
  apply hh s t hst
  funext i c
  unfold actualSubstitutionRead
  congr 1
  apply Subtype.ext
  simp only [heq]

end ActualGap

end

end LTIntRelease.LTInt.P05

