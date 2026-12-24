/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 649. -/
import LTIntRelease.Chapter06.Core.OptimalSubstitution

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section AffineLaw

variable {S D C E H : Type*} [Fintype S] [Fintype D] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem centered_affine_energy (w : D→ℝ)
    (hw : ∀ d,0≤w d) (hw1 : ∑ d,w d=1)
    (v : D→H) (hv : weightedMean w v=0) (a : H) :
    (∑ d,w d*‖a+v d‖^2)=‖a‖^2+∑ d,w d*‖v d‖^2 := by
  have h := weighted_variance_split w hw hw1 v (-a)
  have hc : weightedCenter w v=v := by
    funext d
    simp [weightedCenter,hv]
  rw [hc,hv,weightedRMS_sq _ _ hw,weightedRMS_sq _ _ hw] at h
  simpa [sub_neg_eq_add,add_comm] using h

theorem mixture_scalar_integral (p : S→ℝ) (q : D→ℝ)
    (r : S→D→ℝ) (hmix : ∀ d,∑ s,p s*r s d=q d)
    (f : D→ℝ) :
    (∑ s,p s*∑ d,r s d*f d)=∑ d,q d*f d := by
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_mul,hmix d]

theorem affine_law_rms_eq (p : S→ℝ) (q : D→ℝ)
    (r : S→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (hq : ∀ d,0≤q d) (hq1 : ∑ d,q d=1)
    (hr : ∀ s d,0≤r s d) (hr1 : ∀ s,∑ d,r s d=1)
    (hn : ∀ c,0≤nu c)
    (hmix : ∀ d,∑ s,p s*r s d=q d)
    (e : D→E) (heq : weightedMean q e=0)
    (her : ∀ s,weightedMean (r s) e=0)
    (a : S→C→H) (L : C→E→ₗ[ℝ] H) :
    lawRMS p (fun _=>q) nu (fun s d c=>a s c+L c (e d))=
      lawRMS p r nu (fun s d c=>a s c+L c (e d)) := by
  let F := fun s d c=>a s c+L c (e d)
  let B := fun s=>∑ c,nu c*‖a s c‖^2
  let V := fun d=>∑ c,nu c*‖L c (e d)‖^2
  have hex : ∀ (w : D→ℝ) (hw : ∀ d,0≤w d)
      (hw1 : ∑ d,w d=1) (hv : weightedMean w e=0) (s : S),
      (∑ d,w d*∑ c,nu c*‖F s d c‖^2)=B s+∑ d,w d*V d := by
    classical
    intro w hw hw1 hv s
    have hlin : ∀ c,weightedMean w (fun d=>L c (e d))=0 := by
      intro c
      rw [weightedMean_linear,hv,map_zero]
    have hswap : (∑ d,w d*∑ c,nu c*‖F s d c‖^2)=
        ∑ c,nu c*∑ d,w d*‖F s d c‖^2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hswap]
    simp_rw [show ∀ c,(∑ d,w d*‖F s d c‖^2)=
      ‖a s c‖^2+∑ d,w d*‖L c (e d)‖^2 from
        fun c=>centered_affine_energy w hw hw1 (fun d=>L c (e d)) (hlin c) (a s c)]
    simp only [mul_add,Finset.sum_add_distrib]
    congr 1
    unfold V
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro c hc
    ring
  have hs : lawRMS p (fun _=>q) nu F^2=lawRMS p r nu F^2 := by
    rw [lawRMS_sq _ _ _ hp (fun _=>hq) hn,lawRMS_sq _ _ _ hp hr hn]
    simp_rw [hex q hq hq1 heq,hex (r _) (hr _) (hr1 _) (her _)]
    simp_rw [mul_add,Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul,hp1,one_mul,mixture_scalar_integral p q r hmix V]
  nlinarith [lawRMS_nonneg p (fun _=>q) nu F,lawRMS_nonneg p r nu F]

theorem lawRMS_neg (p : S→ℝ) (q : S→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hq : ∀ s d,0≤q s d) (hn : ∀ c,0≤nu c)
    (F : S→D→C→H) :
    lawRMS p q nu (fun s d c=>-F s d c)=lawRMS p q nu F := by
  have hs : lawRMS p q nu (fun s d c=>-F s d c)^2=lawRMS p q nu F^2 := by
    rw [lawRMS_sq _ _ _ hp hq hn,lawRMS_sq _ _ _ hp hq hn]
    simp
  nlinarith [lawRMS_nonneg p q nu F,lawRMS_nonneg p q nu (fun s d c=>-F s d c)]

-- Apply the substitution bound only to the nonlinear remainder.

theorem substitution_P4_W2 (p : S→ℝ) (q : D→ℝ) (r : S→D→ℝ)
    (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (hq : ∀ d,0≤q d) (hq1 : ∑ d,q d=1)
    (hr : ∀ s d,0≤r s d) (hr1 : ∀ s,∑ d,r s d=1)
    (hn : ∀ c,0≤nu c) (hmix : ∀ d,∑ s,p s*r s d=q d)
    (e : D→E) (heq : weightedMean q e=0)
    (her : ∀ s,weightedMean (r s) e=0)
    (G : S→D→C→H) (target : S→C→H)
    (a : S→C→H) (A : C→E→ₗ[ℝ] H)
    (rho : S→D→C→H)
    (hdecomp : ∀ s d c,G s d c-target s c=a s c+A c (e d)+rho s d c)
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ s i j c,‖rho s i c-rho s j c‖≤L c*dist (e i) (e j)) :
    lawRMS p (fun _=>q) nu (fun s d c=>G s d c-target s c)≤
      lawRMS p r nu (fun s d c=>G s d c-target s c)+
      2*lawRMS p r nu rho+
      Real.sqrt (classW2Squared p (fun _=>q) r e)*Real.sqrt (∑ c,nu c*(L c)^2) := by
  let F := fun s d c=>G s d c-target s c
  let B := fun s d c=>a s c+A c (e d)
  have hF : F=fun s d c=>B s d c+rho s d c :=
    funext fun s=>funext fun d=>funext fun c=>hdecomp s d c
  have hB : B=fun s d c=>F s d c+(-rho s d c) := by
    funext s d c
    dsimp [F,B]
    rw [hdecomp s d c]
    abel
  have hprod := affine_law_rms_eq p q r nu hp hp1 hq hq1 hr hr1 hn
    hmix e heq her a A
  have hnat : lawRMS p r nu B≤lawRMS p r nu F+lawRMS p r nu rho := by
    calc
      _ = lawRMS p r nu (fun s d c=>F s d c+(-rho s d c)) := congrArg (lawRMS p r nu) hB
      _ ≤ _ := by
        have h := lawRMS_triangle p r nu F (fun s d c=>-rho s d c)
        rw [lawRMS_neg p r nu hp hr hn rho] at h
        exact h
  have hnl := substitution_W2_bound p (fun _=>q) r nu hp hp1
    (fun _=>hq) (fun _=>hq1) hr hr1 hn e rho (fun _ _=>0) L hL hlip
  simp only [sub_zero] at hnl
  have hsum : lawRMS p (fun _=>q) nu F≤
      lawRMS p (fun _=>q) nu B+lawRMS p (fun _=>q) nu rho := by
    rw [hF]
    exact lawRMS_triangle _ _ _ _ _
  change lawRMS p (fun _=>q) nu B=lawRMS p r nu B at hprod
  change lawRMS p (fun _=>q) nu F≤lawRMS p r nu F+2*lawRMS p r nu rho+_
  linarith

end AffineLaw

section ActualAffine

variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem actual_residual_centered_laws
    (sigma : X→S) (mu : X→ℝ) (R : X→E)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hR : ∀ s,classAverage sigma mu R s=0) :
    weightedMean (residualLaw mu (residualIndex R)) (fun d=>d.val)=0 ∧
    ∀ s,weightedMean (residualClassLaw mu sigma (residualIndex R) s)
      (fun d=>d.val)=0 := by
  constructor
  · have hmean : weightedMean (residualLaw mu (residualIndex R)) (fun d=>d.val) =
        weightedMean mu R := by
      unfold weightedMean residualLaw classMass classSum
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [residualIndex]
    rw [hmean]
    rw [← average_over_classes sigma mu R hm]
    unfold weightedMean
    simp [hR]
  · intro s
    rw [← hR s]
    unfold residualClassLaw weightedMean classAverage classSum
    simp_rw [div_eq_mul_inv,mul_comm,← smul_smul]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : sigma x=s <;> simp [he,residualIndex]

/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_P4_W2 {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (b : C→H) (A : C→E→ₗ[ℝ] H)
    (rho : S→ residualSupport M.residual→C→H)
    (hrho : ∀ s d c,rho s d c=actualSubstitutionRead M s d c-
      (b c+A c (M.z0+M.value (some s)+d.val)))
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ s i j c,‖rho s i c-rho s j c‖≤L c*dist i.val j.val) :
    let R := residualIndex M.residual
    let p := classMass sigma mu
    let q := residualLaw mu R
    let r := residualClassLaw mu sigma R
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
        ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2)+
      2*lawRMS p r nu rho+
      Real.sqrt (classW2Squared p (fun _=>q) r Subtype.val)*
        Real.sqrt (∑ c,nu c*(L c)^2) := by
  dsimp only
  let R := residualIndex M.residual
  let p := classMass sigma mu
  let q := residualLaw mu R
  let r := residualClassLaw mu sigma R
  obtain ⟨hNat,hSwap⟩ := actual_substitution_norms M mu nu target hmu hn hm
  rw [hNat,hSwap]
  have hp1 : ∑ s,p s=1 := by rw [classMass_total sigma mu,hmu1]
  obtain ⟨hq0,hr0⟩ := actual_residual_centered_laws sigma mu M.residual
    (fun s=>(hm s).ne') hR
  have hd : ∀ s d c,actualSubstitutionRead M s d c-target s c=
      (b c+A c (M.z0+M.value (some s))-target s c)+A c d.val+rho s d c := by
    intro s d c
    rw [hrho s d c,map_add (A c) (M.z0+M.value (some s)) d.val]
    abel
  exact substitution_P4_W2 p q r nu (fun s=>(hm s).le) hp1
    (residualLaw_nonneg mu R hmu) (residualLaw_total mu R hmu1)
    (fun s=>residualClassLaw_nonneg mu sigma R hmu s (hm s))
    (fun s=>residualClassLaw_total mu sigma R s (hm s).ne') hn
    (residualLaw_mixture mu sigma R (fun s=>(hm s).ne'))
    Subtype.val hq0 hr0 (actualSubstitutionRead M) target
    (fun s c=>b c+A c (M.z0+M.value (some s))-target s c) A rho hd L hL hlip

end ActualAffine

end

end LTIntRelease.LTInt.P05

