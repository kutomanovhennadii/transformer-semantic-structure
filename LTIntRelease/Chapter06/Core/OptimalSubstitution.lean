/- Formation and reuse of semantic structures.
In the paper: Sections 5.7, 6.7.
Related paper statements: Proposition 528, Theorem 649. -/
import LTIntRelease.Chapter06.Core.CoupledSubstitution

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section W2
variable {D E S : Type*} [Fintype D] [Fintype S] [PseudoMetricSpace E]

-- Infimum of the squared physical transportation cost, not W1².
/- Paper: Proposition 528 "Functional equivalence of donor remainders" (Section 5.7). -/
def finiteW2Sq (q r : D→ℝ) (e : D→E) : ℝ :=
  sInf (Set.range (fun k : FiniteCoupling q r=>couplingSquaredCost k e))

theorem finiteW2Sq_nonneg (q r : D→ℝ) (e : D→E)
    (k0 : FiniteCoupling q r) : 0≤finiteW2Sq q r e := by
  apply le_csInf
  · exact ⟨_,⟨k0,rfl⟩⟩
  · rintro a ⟨k,rfl⟩
    exact couplingSquaredCost_nonneg k e

/- Paper: Proposition 528 "Functional equivalence of donor remainders" (Section 5.7). -/
theorem finiteW2Sq_le_cost (q r : D→ℝ) (e : D→E)
    (k : FiniteCoupling q r) : finiteW2Sq q r e≤couplingSquaredCost k e := by
  apply csInf_le
  · exact ⟨0,by rintro a ⟨c,rfl⟩; exact couplingSquaredCost_nonneg c e⟩
  · exact ⟨k,rfl⟩

theorem finiteW2Sq_approx (q r : D→ℝ) (e : D→E)
    (k0 : FiniteCoupling q r) (eps : ℝ) (heps : 0<eps) :
    ∃ k : FiniteCoupling q r,couplingSquaredCost k e<finiteW2Sq q r e+eps := by
  have hn : (Set.range (fun k : FiniteCoupling q r=>couplingSquaredCost k e)).Nonempty :=
    ⟨_,⟨k0,rfl⟩⟩
  have hlt : finiteW2Sq q r e<finiteW2Sq q r e+eps := by linarith
  obtain ⟨a,⟨k,rfl⟩,ha⟩ := exists_lt_of_csInf_lt hn hlt
  exact ⟨k,ha⟩

def classW2Squared (p : S→ℝ) (q r : S→D→ℝ) (e : D→E) : ℝ :=
  ∑ s,p s*finiteW2Sq (q s) (r s) e

theorem classW2Squared_nonneg (p : S→ℝ) (q r : S→D→ℝ) (e : D→E)
    (hp : ∀ s,0≤p s) (k0 : ∀ s,FiniteCoupling (q s) (r s)) :
    0≤classW2Squared p q r e := by
  unfold classW2Squared
  exact Finset.sum_nonneg (fun s _=>mul_nonneg (hp s)
    (finiteW2Sq_nonneg (q s) (r s) e (k0 s)))

theorem classW2Squared_approx (p : S→ℝ) (q r : S→D→ℝ) (e : D→E)
    (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (k0 : ∀ s,FiniteCoupling (q s) (r s)) (eps : ℝ) (heps : 0<eps) :
    ∃ k : ∀ s,FiniteCoupling (q s) (r s),
      (∑ s,p s*couplingSquaredCost (k s) e)≤classW2Squared p q r e+eps := by
  classical
  have hex : ∀ s,∃ k : FiniteCoupling (q s) (r s),
      couplingSquaredCost k e<finiteW2Sq (q s) (r s) e+eps :=
    fun s=>finiteW2Sq_approx (q s) (r s) e (k0 s) eps heps
  choose k hk using hex
  refine ⟨k,?_⟩
  calc
    _ ≤ ∑ s,p s*(finiteW2Sq (q s) (r s) e+eps) :=
      Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hk s).le (hp s))
    _ = _ := by
      unfold classW2Squared
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hp1,one_mul]

-- Optimize the same coupling family, with exact limiting infimum.
-- The proof does not require compactness/attainment or a choice
-- of distinct residual representatives with artificially equal weights.
theorem classW2_optimize_bound (p : S→ℝ) (q r : S→D→ℝ) (e : D→E)
    (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (k0 : ∀ s,FiniteCoupling (q s) (r s))
    (a b B : ℝ) (hB : 0≤B)
    (h : ∀ k : ∀ s,FiniteCoupling (q s) (r s),
      a≤b+Real.sqrt (∑ s,p s*couplingSquaredCost (k s) e)*Real.sqrt B) :
    a≤b+Real.sqrt (classW2Squared p q r e)*Real.sqrt B := by
  let A := classW2Squared p q r e
  have hA : 0≤A := classW2Squared_nonneg p q r e hp k0
  change a≤b+Real.sqrt A*Real.sqrt B
  by_contra hn
  have hgap : Real.sqrt A*Real.sqrt B<a-b := by linarith
  have hd : 0<a-b :=
    (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)).trans_lt hgap
  rcases hB.eq_or_lt with hzero|hpos
  · have hh := h k0
    rw [← hzero,Real.sqrt_zero,mul_zero,add_zero] at hh
    linarith
  · have hprod : 0≤Real.sqrt A*Real.sqrt B :=
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
    have hsq : (Real.sqrt A*Real.sqrt B)^2=A*B := by
      rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    have hstrict : A*B<(a-b)^2 := by
      nlinarith [mul_pos (sub_pos.mpr hgap)
        (show 0<a-b+Real.sqrt A*Real.sqrt B from add_pos_of_pos_of_nonneg hd hprod)]
    let eps := ((a-b)^2-A*B)/(2*B)
    have heps : 0<eps := div_pos (sub_pos.mpr hstrict) (by positivity)
    obtain ⟨k,hk⟩ := classW2Squared_approx p q r e hp hp1 k0 eps heps
    let T := ∑ s,p s*couplingSquaredCost (k s) e
    have hT : 0≤T := Finset.sum_nonneg
      (fun s _=>mul_nonneg (hp s) (couplingSquaredCost_nonneg (k s) e))
    have ht : a-b≤Real.sqrt T*Real.sqrt B := by
      have hh := h k
      change a≤b+Real.sqrt T*Real.sqrt B at hh
      linarith
    have hsqT : (Real.sqrt T*Real.sqrt B)^2=T*B := by
      rw [mul_pow,Real.sq_sqrt hT,Real.sq_sqrt hB]
    have hlow : (a-b)^2≤T*B := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht)
        (show 0≤Real.sqrt T*Real.sqrt B+(a-b) from
          add_nonneg (mul_nonneg (Real.sqrt_nonneg T) (Real.sqrt_nonneg B)) hd.le)]
    have hk' : T≤A+eps := hk
    have hupper := mul_le_mul_of_nonneg_right hk' hB
    have heq : eps*B=((a-b)^2-A*B)/2 := by
      dsimp [eps]
      field_simp [hpos.ne']
      ring
    nlinarith

end W2

section OptimalP3
variable {S D C E H : Type*} [Fintype S] [Fintype D] [Fintype C]
  [PseudoMetricSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem substitution_W2_bound (p : S→ℝ) (q r : S→D→ℝ)
    (nu : C→ℝ) (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (hq : ∀ s d,0≤q s d) (hq1 : ∀ s,∑ d,q s d=1)
    (hr : ∀ s d,0≤r s d) (hr1 : ∀ s,∑ d,r s d=1)
    (hn : ∀ c,0≤nu c) (e : D→E)
    (G : S→D→C→H) (target : S→C→H)
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ s i j c,‖G s i c-G s j c‖≤L c*dist (e i) (e j)) :
    lawRMS p q nu (fun s d c=>G s d c-target s c)≤
      lawRMS p r nu (fun s d c=>G s d c-target s c)+
      Real.sqrt (classW2Squared p q r e)*Real.sqrt (∑ c,nu c*(L c)^2) := by
  let k0 := fun s=>productCoupling (q s) (r s) (hq s) (hr s) (hq1 s) (hr1 s)
  exact classW2_optimize_bound p q r e hp hp1 k0 _ _ _
    (Finset.sum_nonneg (fun c _=>mul_nonneg (hn c) (sq_nonneg _)))
    (fun k=>substitution_coupled_bound p q r nu hp hq hr hn k e G target L hL hlip)

theorem lawRMS_triangle (p : S→ℝ) (q : S→D→ℝ) (nu : C→ℝ)
    (F G : S→D→C→H) :
    lawRMS p q nu (fun s d c=>F s d c+G s d c)≤
      lawRMS p q nu F+lawRMS p q nu G := by
  unfold lawRMS
  simp_rw [weightedL2_add]
  exact weightedRMS_triangle _ _ _

end OptimalP3

section PhysicalP3
variable {X S C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def actualSubstitutionRead {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (s : S) (d : residualSupport M.residual) (c : C) : H :=
  M.comp ⟨(M.z0+M.value (some s)+d.val,c),by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp d.property
    rw [← hx]
    exact M.valid (some s) x c⟩

theorem actualSubstitutionRead_eq {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma) (s : S) (x : X) (c : C) :
    actualSubstitutionRead M s (residualIndex M.residual x) c=
      mixedResponse M (some s) x c := by
  unfold actualSubstitutionRead mixedResponse
  congr 1

theorem actual_substitution_norms {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s) :
    let R := residualIndex M.residual
    let p := classMass sigma mu
    let F := fun s d c=>actualSubstitutionRead M s d c-target s c
    (Real.sqrt (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2)=
      lawRMS p (residualClassLaw mu sigma R) nu F) ∧
    (Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)=
      lawRMS p (fun _=>residualLaw mu R) nu F) := by
  dsimp only
  let R := residualIndex M.residual
  let p := classMass sigma mu
  let F := fun s d c=>actualSubstitutionRead M s d c-target s c
  have hp : ∀ s,0≤p s := fun s=>(hm s).le
  have hq : ∀ s d,0≤residualClassLaw mu sigma R s d :=
    fun s=>residualClassLaw_nonneg mu sigma R hmu s (hm s)
  have hr : ∀ d,0≤residualLaw mu R d := residualLaw_nonneg mu R hmu
  obtain ⟨hNat,hSwap⟩ := actual_substitution_loss_laws M mu nu R
    (actualSubstitutionRead M) target (fun s=>(hm s).ne')
    (actualSubstitutionRead_eq M)
  constructor
  · rw [hNat,← Real.sqrt_sq (lawRMS_nonneg p (residualClassLaw mu sigma R) nu F)]
    congr 1
    rw [lawRMS_sq _ _ _ hp hq hn]
    simp [weightedMean,substitutionPsi,smul_eq_mul,F,p,R]
  · rw [hSwap,← Real.sqrt_sq (lawRMS_nonneg p (fun _=>residualLaw mu R) nu F)]
    congr 1
    rw [lawRMS_sq _ _ _ hp (fun _=>hr) hn]
    simp [weightedMean,substitutionPsi,smul_eq_mul,F,p,R]

-- Exact substitution bound on the physical residual image, with natural and donor
-- laws from the same model. The Lipschitz hypothesis on the larger
-- declared domain of the bound implies the displayed finite endpoint condition.
/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_P3_W2 {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hm : ∀ s,0<classMass sigma mu s)
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ s (i j : residualSupport M.residual) c,
      ‖actualSubstitutionRead M s i c-actualSubstitutionRead M s j c‖≤
        L c*dist i.val j.val) :
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
    Real.sqrt (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2)+
      Real.sqrt (classW2Squared (classMass sigma mu)
        (fun _=>residualLaw mu (residualIndex M.residual))
        (residualClassLaw mu sigma (residualIndex M.residual)) Subtype.val)*
        Real.sqrt (∑ c,nu c*(L c)^2) := by
  let R := residualIndex M.residual
  let p := classMass sigma mu
  let q := fun _ : S=>residualLaw mu R
  let r := residualClassLaw mu sigma R
  have hp1 : ∑ s,p s=1 := by rw [classMass_total sigma mu,hmu1]
  obtain ⟨hNat,hSwap⟩ := actual_substitution_norms M mu nu target hmu hn hm
  rw [hNat,hSwap]
  exact substitution_W2_bound p q r nu (fun s=>(hm s).le) hp1
    (fun _=>residualLaw_nonneg mu R hmu) (fun _=>residualLaw_total mu R hmu1)
    (fun s=>residualClassLaw_nonneg mu sigma R hmu s (hm s))
    (fun s=>residualClassLaw_total mu sigma R s (hm s).ne') hn
    Subtype.val (actualSubstitutionRead M) target L hL hlip

end PhysicalP3
end
end LTIntRelease.LTInt.P05
