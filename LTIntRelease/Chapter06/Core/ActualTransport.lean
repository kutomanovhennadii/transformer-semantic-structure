/- Formation and reuse of semantic structures.
In the paper: Sections 6.7, 6.8; Appendix G.4.
Related paper statements: Theorem 639, Proposition 654, Proposition 835. -/
import LTIntRelease.Chapter06.Core.ActualTaylor
import LTIntRelease.Chapter06.Core.FiniteTransport

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section Law
variable {X S D : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype D] [DecidableEq D]

theorem residualLaw_nonneg (mu : X→ℝ) (R : X→D)
    (hmu : ∀ x,0≤ mu x) (d : D) :
    0≤residualLaw mu R d := by
  unfold residualLaw classMass classSum
  exact Finset.sum_nonneg (fun x _=>by split <;> simp [hmu x])

theorem residualLaw_total (mu : X→ℝ) (R : X→D)
    (hmu1 : ∑ x,mu x=1) :
    ∑ d,residualLaw mu R d=1 := by
  rw [show residualLaw mu R=classMass R mu from rfl,classMass_total,hmu1]

theorem residualClassLaw_nonneg (mu : X→ℝ) (sigma : X→S) (R : X→D)
    (hmu : ∀ x,0≤ mu x) (s : S) (hm : 0<classMass sigma mu s) (d : D) :
    0≤residualClassLaw mu sigma R s d := by
  unfold residualClassLaw classSum
  apply div_nonneg _ hm.le
  exact Finset.sum_nonneg (fun x _=>by
    by_cases hs : sigma x=s <;> by_cases hd : R x=d <;> simp [hs,hd,hmu x])

theorem residualClassLaw_total (mu : X→ℝ) (sigma : X→S) (R : X→D)
    (s : S) (hm : classMass sigma mu s≠0) :
    ∑ d,residualClassLaw mu sigma R s d=1 := by
  classical
  unfold residualClassLaw
  rw [← Finset.sum_div]
  have he : (∑ d,classSum sigma (fun x=>if R x=d then mu x else 0) s)=
      classMass sigma mu s := by
    unfold classMass classSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hs : sigma x=s <;> simp [hs]
  rw [he,div_self hm]

-- Conditional law of the actual residual, not independent weights
-- assigned to receiver rows. Repeated residuals are aggregated.
theorem residualLaw_mixture (mu : X→ℝ) (sigma : X→S) (R : X→D)
    (hm : ∀ s,classMass sigma mu s≠0) (d : D) :
    (∑ s,classMass sigma mu s*residualClassLaw mu sigma R s d)=
      residualLaw mu R d := by
  calc
    _ = ∑ s,classSum sigma (fun x=>if R x=d then mu x else 0) s := by
      apply Finset.sum_congr rfl
      intro s hs
      unfold residualClassLaw
      field_simp [hm s]
    _ = _ := by rw [classSum_total]; rfl

end Law

section ActualTransport
variable {X S C D E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype D] [DecidableEq D] [PseudoMetricSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def conditionalW1 (mu : X→ℝ) (sigma : X→S) (R : X→D) (e : D→E)
    (s : S) : ℝ :=
  finiteW1 (residualClassLaw mu sigma R s) (residualLaw mu R) e e

theorem conditionalW1_nonneg (mu : X→ℝ) (sigma : X→S) (R : X→D) (e : D→E)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (s : S) (hm : 0<classMass sigma mu s) :
    0≤conditionalW1 mu sigma R e s := by
  unfold conditionalW1
  exact finiteW1_nonneg _ _ e e (productCoupling _ _
    (residualClassLaw_nonneg mu sigma R hmu s hm)
    (residualLaw_nonneg mu R hmu)
    (residualClassLaw_total mu sigma R s hm.ne')
    (residualLaw_total mu R hmu1))

theorem conditional_response_transport
    (mu : X→ℝ) (sigma : X→S) (R : X→D) (e : D→E)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (s : S) (hm : 0<classMass sigma mu s)
    (G : D→H) (L : ℝ) (hL : 0≤L)
    (hlip : ∀ i j,‖G i-G j‖≤L*dist (e i) (e j)) :
    ‖classAverage sigma mu (fun x=>G (R x)) s-
      weightedMean mu (fun x=>G (R x))‖≤L*conditionalW1 mu sigma R e s := by
  rw [← residualClassLaw_mean mu sigma R G s,← residualLaw_mean mu R G]
  exact finiteW1_response_bound _ _ e e G G
    (productCoupling _ _ (residualClassLaw_nonneg mu sigma R hmu s hm)
      (residualLaw_nonneg mu R hmu)
      (residualClassLaw_total mu sigma R s hm.ne')
      (residualLaw_total mu R hmu1)) L hL hlip

end ActualTransport

section ProjectionTransport
variable {X S C H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- This is the same class/context projection as in ReuseBounds, expressed
-- through conditional minus unconditional expectation.
theorem rawQ_conditional_difference (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0)
    (F : X→C→H) (s : S) (c : C) :
    rawQ sigma mu nu F s c =
      weightedCenter nu
        (fun d=>classAverage sigma mu (fun x=>F x d) s-
          weightedMean mu (fun x=>F x d)) c := by
  classical
  unfold rawQ weightedCenter
  -- Commute the two conditional/linear operations before subtracting.
  change classAverage sigma mu (fun x=>weightedCenter nu (F x) c) s-
      weightedMean (classMass sigma mu)
        (fun t=>classAverage sigma mu (fun x=>weightedCenter nu (F x) c) t)=_
  rw [average_over_classes sigma mu _ hm]
  have hc := classAverage_linear sigma mu F (centerAtMap (H:=H) nu c) s
  have hw := weightedMean_linear mu F (centerAtMap (H:=H) nu c)
  change classAverage sigma mu (fun x=>weightedCenter nu (F x) c) s=
      weightedCenter nu (classAverage sigma mu F s) c at hc
  change weightedMean mu (fun x=>weightedCenter nu (F x) c)=
      weightedCenter nu (weightedMean mu F) c at hw
  rw [hc,hw]
  rw [← weighted_center_sub]
  have hdiff : (fun d => classAverage sigma mu F s d - weightedMean mu F d) =
      (fun d => classAverage sigma mu (fun x => F x d) s - weightedMean mu (fun x => F x d)) := by
    funext d
    rw [classAverage_context_eval,weightedMean_context_eval]
  rw [hdiff]
  rfl

-- Tensor product of a class-wise distance and a context-wise slope.
-- The squared RMS factorizes exactly; no Jensen replacement of RMS.
theorem transport_rms_product (pi : S→ℝ) (nu : C→ℝ)
    (hp : ∀ s,0≤pi s) (hn : ∀ c,0≤nu c)
    (hn1 : ∑ c,nu c=1) (F : S→C→H)
    (w : S→ℝ) (L : C→ℝ) (hw : ∀ s,0≤w s) (hL : ∀ c,0≤L c)
    (hb : ∀ s c,‖F s c‖≤w s*L c) :
    weightedRMS pi (fun s=>contextCentered nu (F s))≤
      Real.sqrt (∑ s,pi s*(w s)^2)*Real.sqrt (∑ c,nu c*(L c)^2) := by
  let A := ∑ s,pi s*(w s)^2
  let B := ∑ c,nu c*(L c)^2
  have hA : 0≤A := Finset.sum_nonneg (fun s _=>mul_nonneg (hp s) (sq_nonneg _))
  have hB : 0≤B := Finset.sum_nonneg (fun c _=>mul_nonneg (hn c) (sq_nonneg _))
  have hi : ∀ s,‖contextCentered nu (F s)‖^2≤(w s)^2*B := by
    intro s
    have hc := weighted_center_contraction nu hn hn1 (F s)
    change ‖contextCentered nu (F s)‖≤weightedRMS nu (F s) at hc
    have hc2 : ‖contextCentered nu (F s)‖^2≤weightedRMS nu (F s)^2 := by
      nlinarith [norm_nonneg (contextCentered nu (F s)),weightedRMS_nonneg nu (F s)]
    apply hc2.trans
    rw [weightedRMS_sq nu _ hn]
    calc
      _ ≤ ∑ c,nu c*(w s*L c)^2 := by
        apply Finset.sum_le_sum
        intro c hc'
        apply mul_le_mul_of_nonneg_left _ (hn c)
        nlinarith [norm_nonneg (F s c),mul_nonneg (hw s) (hL c),hb s c]
      _ = _ := by
        dsimp [B]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc'
        ring
  have hs : weightedRMS pi (fun s=>contextCentered nu (F s))^2≤A*B := by
    rw [weightedRMS_sq pi _ hp]
    calc
      _ ≤ ∑ s,pi s*((w s)^2*B) :=
        Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hi s) (hp s))
      _ = _ := by
        dsimp [A]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s hs
        ring
  have he : (Real.sqrt A*Real.sqrt B)^2=A*B := by
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  nlinarith [weightedRMS_nonneg pi (fun s=>contextCentered nu (F s)),
    mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

end ProjectionTransport

section MarkedTransport
variable {X S C D E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Exact support: D may be instantiated with the finite range of R.
-- The embedding e need not enumerate any point outside that range.
/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7);
   Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem actual_projected_transport (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (R : X→D) (e : D→E) (G : C→D→H)
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j)) :
    ‖projectedTable sigma mu nu (fun x c=>G c (R x))‖≤
      Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  let F := fun s c=>classAverage sigma mu (fun x=>G c (R x)) s-
      weightedMean mu (fun x=>G c (R x))
  rw [projectedTable_coordinates]
  have he : (fun s=>weightedL2 nu (rawQ sigma mu nu (fun x c=>G c (R x)) s))=
      fun s=>contextCentered nu (F s) := by
    funext s
    unfold contextCentered
    apply congrArg (weightedL2 nu)
    funext c
    exact rawQ_conditional_difference sigma mu nu (fun s=>(hm s).ne') (fun x c => G c (R x)) s c
  rw [he]
  exact transport_rms_product (classMass sigma mu) nu (fun s=>(hm s).le)
    hn hn1 F (conditionalW1 mu sigma R e) L
    (fun s=>conditionalW1_nonneg mu sigma R e hmu hmu1 s (hm s)) hL
    (fun s c=>by
      rw [mul_comm]
      exact conditional_response_transport mu sigma R e hmu hmu1 s (hm s) (G c) (L c)
        (hL c) (hlip c))

-- If the conditional residual laws are identical, every
-- actual reader and every fixed value (including none) has zero Q.
/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem actual_independent_residual_all_values {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hm : ∀ s,classMass sigma mu s≠0)
    (R : X→D) (e : D→E) (hr : ∀ x,e (R x)=M.residual x)
    (G : Option S→C→D→H)
    (hG : ∀ t x c,mixedResponse M t x c=G t c (R x))
    (hind : ∀ s,residualClassLaw mu sigma R s=residualLaw mu R) :
    ∀ t,actualRegeneration M mu nu t=0 := by
  intro t
  rw [← fixedContent_norm M mu nu t]
  change ‖projectedTable sigma mu nu (mixedResponse M t)‖=0
  have he : mixedResponse M t=fun x c=>G t c (R x) :=
    funext fun x=>funext fun c=>hG t x c
  rw [he,projectedTable_coordinates]
  have hz : ∀ s c,rawQ sigma mu nu (fun x c=>G t c (R x)) s c=0 := by
    intro s c
    rw [rawQ_conditional_difference sigma mu nu hm]
    have hh : (fun d=>classAverage sigma mu (fun x=>G t d (R x)) s-
        weightedMean mu (fun x=>G t d (R x)))=0 := by
      funext d
      rw [independent_residual_zero mu sigma R (G t d) hind s,sub_self]
      rfl
    rw [hh]
    simp [weightedCenter,weightedMean]
  have hz' : weightedL2 (classMass sigma mu)
      (fun s=>weightedL2 nu (rawQ sigma mu nu (fun x c=>G t c (R x)) s))=0 := by
    ext s c
    simp [weightedL2_apply,hz]
  rw [hz',norm_zero]

-- R for the full class subspace, prior to taking the infimum over
-- affine/context-independent corrections. The reader is the real one.
theorem actual_transport_corrected {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (R : X→D) (e : D→E) (hr : ∀ x,e (R x)=M.residual x)
    (G : C→D→H) (b : C→H) (A : C→E→ₗ[ℝ] H) (common : D→H)
    (t : Option S)
    (hG : ∀ x c,mixedResponse M t x c=
      b c+A c (M.residual x)+common (R x)+G c (R x))
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j)) :
    actualRegeneration M mu nu t≤
      Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  let F := fun x c=>G c (R x)
  let rem := fun x c=>common (R x)+F x c
  have hq := rawQ_taylor_cancel sigma mu nu hmu1 (fun s=>(hm s).ne')
    M.residual hR b A (mixedResponse M t) rem
    (fun x c=>by rw [hG]; dsimp [rem,F]; abel)
  have hc : ∀ x c,weightedCenter nu (rem x) c=weightedCenter nu (F x) c := by
    intro x c
    dsimp [rem]
    classical
    have hh := weightedCenter_affine nu hn1 (F x)
      (LinearMap.id : H→ₗ[ℝ] H) (common (R x)) c
    simpa [add_comm] using hh
  have hqr : ∀ s c,rawQ sigma mu nu rem s c=rawQ sigma mu nu F s c := by
    intro s c
    unfold rawQ
    simp_rw [hc]
  have he : projectedTable sigma mu nu (mixedResponse M t)=projectedTable sigma mu nu F := by
    rw [projectedTable_coordinates,projectedTable_coordinates]
    apply congrArg (weightedL2 (classMass sigma mu))
    funext s
    apply congrArg (weightedL2 nu)
    funext c
    exact (hq s c).trans (hqr s c)
  rw [← fixedContent_norm M mu nu t]
  change ‖projectedTable sigma mu nu (mixedResponse M t)‖≤_
  rw [he]
  exact actual_projected_transport sigma mu nu hmu hmu1 hn hn1 hm R e G L hL hlip

end MarkedTransport

section InfBudget
-- Taking the infimum over all admissible affine/common corrections
-- preserves the multiplicative estimate. Handle W=0 separately.
/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7). -/
theorem transport_infimum (rho W : ℝ) (hW : 0≤W)
    (B : Set ℝ) (hne : B.Nonempty) (h : ∀ b∈B,rho≤W*b) :
    rho≤W*sInf B := by
  rcases hW.eq_or_lt with hz|hp
  · obtain ⟨b,hb⟩ := hne
    rw [← hz,zero_mul]
    simpa [← hz] using h b hb
  · have hl : rho/W≤sInf B := by
      apply le_csInf hne
      intro b hb
      exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using h b hb)
    exact (by simpa [mul_comm] using (div_le_iff₀ hp).mp hl)

end InfBudget
end
end LTIntRelease.LTInt.P05
