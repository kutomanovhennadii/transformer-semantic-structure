/- Formation and reuse of semantic structures.
In the paper: Sections 5.7, 6.7, 7.2.
Related paper statements: Proposition 528, Theorem 649, Proposition 701. -/
import LTIntRelease.Chapter06.Core.ActualMomentSubstitution

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section ActualLoss
variable {X S D C E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def substitutionPsi (nu : C→ℝ) (G : S→D→C→H)
    (target : S→C→H) (s : S) (d : D) : ℝ :=
  ∑ c,nu c*‖G s d c-target s c‖^2

-- The same actual continuation and membership in the declared domain are required, for
-- every donor class, recipient residual and context.
/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_substitution_loss_laws {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (R : X→D)
    (G : S→D→C→H) (target : S→C→H)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hG : ∀ s x c,G s (R x) c=mixedResponse M (some s) x c) :
    (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2)=
      weightedMean (classMass sigma mu)
        (fun s=>weightedMean (residualClassLaw mu sigma R s)
          (substitutionPsi nu G target s)) ∧
    (∑ y,mu y*∑ x,mu x*∑ c,nu c*
        ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)=
      weightedMean (classMass sigma mu)
        (fun s=>weightedMean (residualLaw mu R)
          (substitutionPsi nu G target s)) := by
  constructor
  · have h := natural_class_residual_loss_law mu sigma R
      (substitutionPsi nu G target) hm
    unfold naturalClassResidualLoss substitutionPsi at h
    simp_rw [hG,mixed_natural_diagonal] at h
    simpa [weightedMean,smul_eq_mul] using h
  · have h := independent_donor_recipient_loss mu sigma R
      (substitutionPsi nu G target) hm
    rw [swapped_class_residual_loss_law] at h
    simp_rw [substitutionPsi,hG] at h
    simpa [weightedMean,smul_eq_mul] using h

theorem actual_independent_substitution_rms {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (R : X→D)
    (G : S→D→C→H) (target : S→C→H)
    (hm : ∀ s,classMass sigma mu s≠0)
    (hG : ∀ s x c,G s (R x) c=mixedResponse M (some s) x c)
    (hind : ∀ s,residualClassLaw mu sigma R s=residualLaw mu R) :
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)=
    Real.sqrt (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2) := by
  obtain ⟨hn,hs⟩ := actual_substitution_loss_laws M mu nu R G target hm hG
  rw [hn,hs]
  simp_rw [hind]

end ActualLoss

section CoupledGeometry
variable {S D C E H : Type*} [Fintype S] [Fintype D] [Fintype C]
  [PseudoMetricSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def lawRMS (p : S→ℝ) (q : S→D→ℝ) (nu : C→ℝ)
    (F : S→D→C→H) : ℝ :=
  weightedRMS p (fun s=>weightedL2 (q s) (fun d=>weightedL2 nu (F s d)))

def jointRMS (p : S→ℝ) (m : S→D→D→ℝ) (nu : C→ℝ)
    (F : S→D→D→C→H) : ℝ :=
  weightedRMS p (fun s=>weightedL2 (fun ij : D×D=>m s ij.1 ij.2)
    (fun ij=>weightedL2 nu (F s ij.1 ij.2)))

theorem lawRMS_nonneg (p : S→ℝ) (q : S→D→ℝ) (nu : C→ℝ)
    (F : S→D→C→H) : 0≤lawRMS p q nu F := norm_nonneg _

theorem jointRMS_nonneg (p : S→ℝ) (m : S→D→D→ℝ) (nu : C→ℝ)
    (F : S→D→D→C→H) : 0≤jointRMS p m nu F := norm_nonneg _

theorem lawRMS_sq (p : S→ℝ) (q : S→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hq : ∀ s d,0≤q s d) (hn : ∀ c,0≤nu c)
    (F : S→D→C→H) :
    lawRMS p q nu F^2=∑ s,p s*∑ d,q s d*∑ c,nu c*‖F s d c‖^2 := by
  unfold lawRMS
  rw [weightedRMS_sq _ _ hp]
  apply Finset.sum_congr rfl
  intro s hs
  change p s*weightedRMS (q s) (fun d=>weightedL2 nu (F s d))^2=_
  rw [weightedRMS_sq _ _ (hq s)]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  change q s d*weightedRMS nu (F s d)^2=_
  rw [weightedRMS_sq _ _ hn]

theorem jointRMS_sq (p : S→ℝ) (m : S→D→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hm : ∀ s i j,0≤ m s i j) (hn : ∀ c,0≤nu c)
    (F : S→D→D→C→H) :
    jointRMS p m nu F^2=∑ s,p s*∑ i,∑ j,m s i j*∑ c,nu c*‖F s i j c‖^2 := by
  unfold jointRMS
  rw [weightedRMS_sq _ _ hp]
  apply Finset.sum_congr rfl
  intro s hs
  change p s*weightedRMS (fun ij : D×D=>m s ij.1 ij.2)
    (fun ij=>weightedL2 nu (F s ij.1 ij.2))^2=_
  rw [weightedRMS_sq (fun ij : D×D=>m s ij.1 ij.2) _ (fun ij=>hm s ij.1 ij.2),Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change m s i j*weightedRMS nu (F s i j)^2=_
  rw [weightedRMS_sq _ _ hn]

theorem jointRMS_left (p : S→ℝ) (q r : S→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hq : ∀ s d,0≤q s d) (hn : ∀ c,0≤nu c)
    (k : ∀ s,FiniteCoupling (q s) (r s)) (F : S→D→C→H) :
    jointRMS p (fun s=>(k s).mass) nu (fun s i _ c=>F s i c)=
      lawRMS p q nu F := by
  have he : jointRMS p (fun s=>(k s).mass) nu (fun s i _ c=>F s i c)^2=
      lawRMS p q nu F^2 := by
    rw [jointRMS_sq _ _ _ hp (fun s=>(k s).nonneg) hn,lawRMS_sq _ _ _ hp hq hn]
    apply Finset.sum_congr rfl
    intro s hs
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul,(k s).left i]
  nlinarith [jointRMS_nonneg p (fun s=>(k s).mass) nu (fun s i _ c=>F s i c),
    lawRMS_nonneg p q nu F]

theorem jointRMS_right (p : S→ℝ) (q r : S→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hr : ∀ s d,0≤r s d) (hn : ∀ c,0≤nu c)
    (k : ∀ s,FiniteCoupling (q s) (r s)) (F : S→D→C→H) :
    jointRMS p (fun s=>(k s).mass) nu (fun s _ j c=>F s j c)=
      lawRMS p r nu F := by
  have he : jointRMS p (fun s=>(k s).mass) nu (fun s _ j c=>F s j c)^2=
      lawRMS p r nu F^2 := by
    rw [jointRMS_sq _ _ _ hp (fun s=>(k s).nonneg) hn,lawRMS_sq _ _ _ hp hr hn]
    apply Finset.sum_congr rfl
    intro s hs
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul,(k s).right j]
  nlinarith [jointRMS_nonneg p (fun s=>(k s).mass) nu (fun s _ j c=>F s j c),
    lawRMS_nonneg p r nu F]

theorem jointRMS_triangle (p : S→ℝ) (m : S→D→D→ℝ) (nu : C→ℝ)
    (F G : S→D→D→C→H) :
    jointRMS p m nu (fun s i j c=>F s i j c+G s i j c)≤
      jointRMS p m nu F+jointRMS p m nu G := by
  unfold jointRMS
  simp_rw [weightedL2_add]
  exact weightedRMS_triangle _ _ _

/- Paper: Proposition 528 "Functional equivalence of donor remainders" (Section 5.7). -/
def couplingSquaredCost {p q : D→ℝ}
    (k : FiniteCoupling p q) (e : D→E) : ℝ :=
  ∑ i,∑ j,k.mass i j*dist (e i) (e j)^2

theorem couplingSquaredCost_nonneg {p q : D→ℝ}
    (k : FiniteCoupling p q) (e : D→E) : 0≤couplingSquaredCost k e := by
  unfold couplingSquaredCost
  exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg
    (fun j _=>mul_nonneg (k.nonneg i j) (sq_nonneg _)))

-- No centering: this is the full error of actual responses.
theorem jointRMS_lipschitz (p : S→ℝ) (q r : S→D→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤p s) (hn : ∀ c,0≤nu c)
    (k : ∀ s,FiniteCoupling (q s) (r s))
    (e : D→E) (F : S→D→D→C→H) (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hb : ∀ s i j c,‖F s i j c‖≤L c*dist (e i) (e j)) :
    jointRMS p (fun s=>(k s).mass) nu F≤
      Real.sqrt (∑ s,p s*couplingSquaredCost (k s) e)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  let A := ∑ s,p s*couplingSquaredCost (k s) e
  let B := ∑ c,nu c*(L c)^2
  have ha : 0≤A := Finset.sum_nonneg
    (fun s _=>mul_nonneg (hp s) (couplingSquaredCost_nonneg (k s) e))
  have hb0 : 0≤B := Finset.sum_nonneg (fun c _=>mul_nonneg (hn c) (sq_nonneg _))
  have hs : jointRMS p (fun s=>(k s).mass) nu F^2≤A*B := by
    rw [jointRMS_sq _ _ _ hp (fun s=>(k s).nonneg) hn]
    calc
      _ ≤ ∑ s,p s*∑ i,∑ j,(k s).mass i j*
          ∑ c,nu c*(L c*dist (e i) (e j))^2 := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (hp s)
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ ((k s).nonneg i j)
        apply Finset.sum_le_sum
        intro c hc
        apply mul_le_mul_of_nonneg_left _ (hn c)
        exact pow_le_pow_left₀ (norm_nonneg _) (hb s i j c) 2
      _ = A*B := by
        have fact (i j : D) :
            (∑ c,nu c*(L c*dist (e i) (e j))^2) = dist (e i) (e j)^2*B := by
          unfold B
          simp_rw [mul_pow,← mul_assoc,← Finset.sum_mul]
          rw [mul_comm]
        unfold A couplingSquaredCost
        simp_rw [fact,← mul_assoc,← Finset.sum_mul,← mul_assoc,← Finset.sum_mul]
  have hprod : 0≤Real.sqrt A*Real.sqrt B :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : (Real.sqrt A*Real.sqrt B)^2=A*B := by
    rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb0]
  nlinarith [hs,he,jointRMS_nonneg p (fun s=>(k s).mass) nu F]

-- The substitution bound with any exact coupling family. Optimal W2 is derived separately
-- from the infimum over these actual nonnegative marginal couplings.
/- Paper: Proposition 701 "Comparison of the mixed and the natural law" (Section 7.2). -/
theorem substitution_coupled_bound (p : S→ℝ) (q r : S→D→ℝ)
    (nu : C→ℝ) (hp : ∀ s,0≤p s) (hq : ∀ s d,0≤q s d)
    (hr : ∀ s d,0≤r s d) (hn : ∀ c,0≤nu c)
    (k : ∀ s,FiniteCoupling (q s) (r s)) (e : D→E)
    (G : S→D→C→H) (target : S→C→H)
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ s i j c,‖G s i c-G s j c‖≤L c*dist (e i) (e j)) :
    lawRMS p q nu (fun s d c=>G s d c-target s c)≤
      lawRMS p r nu (fun s d c=>G s d c-target s c)+
      Real.sqrt (∑ s,p s*couplingSquaredCost (k s) e)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  let F : S→D→D→C→H := fun s _ j c=>G s j c-target s c
  let Df := fun s i j c=>G s i c-G s j c
  have he : (fun s i j c=>G s i c-target s c)=
      fun s i j c=>F s i j c+Df s i j c := by
    funext s i j c
    dsimp [F,Df]
    abel
  rw [← jointRMS_left p q r nu hp hq hn k,← jointRMS_right p q r nu hp hr hn k,he]
  exact (jointRMS_triangle p (fun s=>(k s).mass) nu F Df).trans
    (add_le_add_left (jointRMS_lipschitz p q r nu hp hn k e Df L hL hlip) _)

end CoupledGeometry
end
end LTIntRelease.LTInt.P05
