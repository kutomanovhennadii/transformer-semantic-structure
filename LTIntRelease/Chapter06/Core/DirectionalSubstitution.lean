/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Theorem 649. -/
import LTIntRelease.Chapter06.Core.SubstitutionGap

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section DirectionalTaylor

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

-- Only the second derivative along the single displacement is used.

theorem second_remainder_on_direction
    (G : E→H) (DG : E→E→L[ℝ] H) (DDG : E→E→L[ℝ] (E→L[ℝ] H))
    (z v : E)
    (h1 : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt G (DG (z+t • v)) (z+t • v))
    (h2 : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt DG (DDG (z+t • v)) (z+t • v))
    (K : ℝ) (hK : 0≤K)
    (hb : ∀ t∈Icc (0:ℝ) 1,‖DDG (z+t • v) v v‖≤K*‖v‖^2) :
    ‖G (z+v)-G z-DG z v‖≤K*‖v‖^2/2 := by
  have hd1 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>G (z+u • v)) (DG (z+t • v) v) t := by
    intro t ht
    exact (h1 t ht).comp_hasDerivAt t (affine_segment_derivative z v t)
  have hd2 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun u:ℝ=>DG (z+u • v) v) (DDG (z+t • v) v v) t := by
    intro t ht
    have h := (h2 t ht).comp_hasDerivAt t (affine_segment_derivative z v t)
    exact (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt t h
  let y := G (z+v)-G z-DG z v
  obtain ⟨L,hL,hy⟩ := exists_dual_vector'' ℝ y
  have ht := scalar_second_remainder_upper (fun t=>L (G (z+t • v)))
    (fun t=>L (DG (z+t • v) v)) (fun t=>L (DDG (z+t • v) v v))
    (K*‖v‖^2) 1 zero_le_one
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd1 t h))
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd2 t h))
    (fun t h=>by
      let w := DDG (z+t • v) v v
      have hw : L w ≤ ‖L w‖ := le_abs_self _
      exact hw.trans ((L.le_opNorm w).trans
        ((mul_le_of_le_one_left (norm_nonneg w) hL).trans (hb t h))))
  change L y = ‖y‖ at hy
  change ‖y‖ ≤ _
  rw [← hy]
  simpa [y,map_sub] using ht

end DirectionalTaylor

section AveragedDirection

variable {X S C I E H : Type*} [Fintype X] [Fintype S] [Fintype C]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem centered_donor_average_remainder
    (p : S→ℝ) (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (J : S→E) (hJ : weightedMean p J=0)
    (B : H) (A : E→ₗ[ℝ] H) (V : S→H) (K : ℝ)
    (hK : 0≤K)
    (hb : ∀ s,‖V s-B-A (J s)‖≤K*‖J s‖^2/2) :
    ‖weightedMean p V-B‖≤K*(∑ s,p s*‖J s‖^2)/2 := by
  classical
  let rem := fun s=>V s-B-A (J s)
  have he : weightedMean p rem=weightedMean p V-B := by
    unfold rem weightedMean
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hp1,one_smul]
    have hz := weightedMean_linear p J A
    rw [hJ,map_zero] at hz
    change (∑ s,p s • A (J s))=0 at hz
    rw [hz,sub_zero]
  rw [← he]
  calc
    _ ≤ ∑ s,p s*‖rem s‖ := weighted_mean_norm_le p hp rem
    _ ≤ ∑ s,p s*(K*‖J s‖^2/2) :=
      Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (hb s) (hp s))
    _ = _ := by
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s hs
      ring

-- Full L² error, not a norm of pointwise means before squaring.

theorem directionalProjection_full_contraction
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→C→H) :
    weightedRMS mu (directionalProjection mu h nu F)≤
      weightedRMS mu (fun x=>weightedL2 nu (F x)) := by
  apply (directionalProjection_context_contraction mu h nu hmu ho F).trans
  apply weightedRMS_sq_mono mu hmu
  intro x
  exact weighted_center_contraction nu hn hn1 (F x)

theorem directionalProjection_context_only_zero
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hc : ∀ i,∑ x,mu x*h i x=0) (f : C→H) :
    directionalProjection mu h nu (fun _=>f)=0 := by
  funext x
  rw [directionalProjection_apply]
  have hb : ∀ i c,basisCoeff mu h (fun _=>f c) i=0 := by
    intro i c
    unfold basisCoeff weightedMean
    rw [← Finset.sum_smul,hc i,zero_smul]
  simp_rw [hb]
  apply Finset.sum_eq_zero
  intro i _
  have hz : contextCentered nu (fun _ : C=>(0:H))=0 := by
    ext c
    simp [contextCentered,weightedCenter,weightedMean,weightedL2_apply]
  rw [hz,smul_zero]

theorem donor_average_error_RMS
    (mu : X→ℝ) (p : S→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (hn : ∀ c,0≤nu c)
    (F : X→S→C→H) :
    weightedRMS mu (fun x=>weightedL2 nu
      (fun c=>weightedMean p (fun s=>F x s c)))≤
      weightedRMS mu (fun x=>weightedL2 p (fun s=>weightedL2 nu (F x s))) := by
  apply (sq_le_sq₀ (weightedRMS_nonneg _ _) (weightedRMS_nonneg _ _)).mp
  rw [weightedRMS_sq _ _ hmu,weightedRMS_sq _ _ hmu]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hmu x)
  have he : weightedL2 nu (fun c=>weightedMean p (fun s=>F x s c))=
      weightedMean p (fun s=>weightedL2 nu (F x s)) := by
    classical
    change _ = weightedMean p (fun s => weightedL2Map nu (F x s))
    rw [weightedMean_linear]
    apply congrArg (weightedL2Map nu)
    funext c
    exact (weightedMean_context_eval p (F x) c).symm
  rw [he]
  exact weighted_mean_jensen_sq p hp hp1 (fun s=>weightedL2 nu (F x s))

-- Sharp constant: the donor second moment, not its fourth moment.

theorem constant_context_budget
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (hn : ∀ c,0≤nu c)
    (F : X→C→H) (K : C→ℝ) (hK : ∀ c,0≤K c)
    (B : ℝ) (hB : 0≤B) (hb : ∀ x c,‖F x c‖≤K c*B/2) :
    weightedRMS mu (fun x=>weightedL2 nu (F x))≤
      Real.sqrt (∑ c,nu c*(K c)^2)*B/2 := by
  let L := Real.sqrt (∑ c,nu c*(K c)^2)*B/2
  have hL : 0≤L := by dsimp [L]; positivity
  have hrow : ∀ x,‖weightedL2 nu (F x)‖≤L := by
    intro x
    change weightedRMS nu (F x)≤L
    have hs : weightedRMS nu (F x)^2≤L^2 := by
      rw [weightedRMS_sq _ _ hn]
      calc
        _ ≤ ∑ c,nu c*(K c*B/2)^2 := by
          apply Finset.sum_le_sum
          intro c hc
          apply mul_le_mul_of_nonneg_left _ (hn c)
          exact pow_le_pow_left₀ (norm_nonneg _) (hb x c) 2
        _ = _ := by
          dsimp [L]
          rw [div_pow,mul_pow,Real.sq_sqrt (Finset.sum_nonneg
            (fun c _=>mul_nonneg (hn c) (sq_nonneg _)))]
          rw [Finset.sum_mul,Finset.sum_div]
          apply Finset.sum_congr rfl
          intro c hc
          ring
    nlinarith [weightedRMS_nonneg nu (F x)]
  apply (sq_le_sq₀ (weightedRMS_nonneg _ _) hL).mp
  rw [weightedRMS_sq _ _ hmu]
  calc
    _ ≤ ∑ x,mu x*L^2 := Finset.sum_le_sum fun x _=>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hrow x) 2) (hmu x)
    _ = _ := by rw [← Finset.sum_mul,hmu1,one_mul]

theorem substitution_P7_projection
    (mu : X→ℝ) (p : S→ℝ) (nu : C→ℝ) (h : I→X→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hp : ∀ s,0≤p s) (hp1 : ∑ s,p s=1)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (J : S→E) (hJ : weightedMean p J=0)
    (Y0 : X→C→H) (Y : X→S→C→H) (T : S→C→H)
    (A : X→C→E→ₗ[ℝ] H)
    (K : C→ℝ) (hK : ∀ c,0≤K c)
    (hrem : ∀ x s c,‖Y x s c-Y0 x c-A x c (J s)‖≤K c*‖J s‖^2/2) :
    weightedRMS mu (directionalProjection mu h nu Y0)≤
      weightedRMS mu (fun x=>weightedL2 p (fun s=>weightedL2 nu
        (fun c=>Y x s c-T s c)))+
      Real.sqrt (∑ c,nu c*(K c)^2)*(∑ s,p s*‖J s‖^2)/2 := by
  let F := fun x c=>weightedMean p (fun s=>Y x s c-T s c)
  let t := fun c=>weightedMean p (fun s=>T s c)
  let D := fun x c=>Y0 x c-weightedMean p (fun s=>Y x s c)
  have hF : ∀ x c,Y0 x c=F x c+t c+D x c := by
    intro x c
    dsimp [F,t,D]
    simp only [weightedMean,smul_sub,Finset.sum_sub_distrib]
    abel
  have hsum : Y0=fun x c=>(F x c+t c)+D x c :=
    funext fun x=>funext fun c=>hF x c
  have hzero := directionalProjection_context_only_zero mu h nu hc t
  have he : directionalProjection mu h nu Y0=
      fun x=>directionalProjection mu h nu F x+directionalProjection mu h nu D x := by
    rw [hsum,directionalProjection_add,directionalProjection_add,hzero]
    simp
  have hD : ∀ x c,‖D x c‖≤K c*(∑ s,p s*‖J s‖^2)/2 := by
    intro x c
    dsimp [D]
    rw [norm_sub_rev]
    exact centered_donor_average_remainder p hp hp1 J hJ
      (Y0 x c) (A x c) (fun s=>Y x s c) (K c) (hK c) (fun s=>hrem x s c)
  rw [he]
  apply (weightedRMS_triangle mu _ _).trans
  apply add_le_add
  · exact (directionalProjection_full_contraction mu h nu hmu hn hn1 ho F).trans
      (donor_average_error_RMS mu p nu hmu hp hp1 hn (fun x s c=>Y x s c-T s c))
  · exact (directionalProjection_full_contraction mu h nu hmu hn hn1 ho D).trans
      (constant_context_budget mu nu hmu hmu1 hn D K hK _
        (Finset.sum_nonneg (fun s _=>mul_nonneg (hp s) (sq_nonneg _))) hD)

/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem P7_positive_causal_margin (a e eps k j rho : ℝ)
    (hcausal : a-e-rho≤j) (hP7 : rho≤eps+k) :
    a-e-eps-k≤j := by linarith

/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem P7_independent_causal_margin (a e eps k j rho : ℝ)
    (hcausal : a-e-rho≤j) (hP7 : rho≤eps+k) (hind : eps=e) :
    a-2*e-k≤j := by linarith

end AveragedDirection

section PhysicalP7

variable {X S C I E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- The continuation on every segment is the declared physical G,
-- and at its endpoints it agrees with the SAME M.comp.

/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_P7_directional_remainder {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (G : C→E→H) (DG : C→E→E→L[ℝ] H)
    (DDG : C→E→E→L[ℝ] (E→L[ℝ] H))
    (hG : ∀ c z (hz : (z,c)∈M.D),G c z=M.comp ⟨(z,c),hz⟩)
    (hseg : ∀ x s c t,t∈Icc (0:ℝ) 1→
      (M.z0+M.residual x+t • M.value (some s),c)∈M.D)
    (h1 : ∀ c z,(z,c)∈M.D→HasFDerivAt (G c) (DG c z) z)
    (h2 : ∀ c z,(z,c)∈M.D→HasFDerivAt (DG c) (DDG c z) z)
    (K : C→ℝ) (hK : ∀ c,0≤K c)
    (hB : ∀ x s c t,t∈Icc (0:ℝ) 1→
      ‖DDG c (M.z0+M.residual x+t • M.value (some s))
        (M.value (some s)) (M.value (some s))‖≤K c*‖M.value (some s)‖^2/2*2) :
    ∀ x s c,‖mixedResponse M (some s) x c-mixedResponse M none x c-
      DG c (M.z0+M.residual x) (M.value (some s))‖≤
        K c*‖M.value (some s)‖^2/2 := by
  intro x s c
  let z := M.z0+M.residual x
  let v := M.value (some s)
  have hzero : (z,c)∈M.D := by
    simpa [z] using hseg x s c 0 (by simp)
  have hone : (z+v,c)∈M.D := by
    simpa [z,v] using hseg x s c 1 (by simp)
  have he0 : mixedResponse M none x c=G c z := by
    rw [hG c z hzero]
    unfold mixedResponse
    congr 1
    apply Subtype.ext
    simp [z,M.neutral]
  have he1 : mixedResponse M (some s) x c=G c (z+v) := by
    rw [hG c (z+v) hone]
    unfold mixedResponse
    congr 1
    apply Subtype.ext
    simp only [z,v]
    congr 1
    abel
  rw [he1,he0]
  apply second_remainder_on_direction (G c) (DG c) (DDG c) z v
    (fun t ht=>h1 c _ (hseg x s c t ht))
    (fun t ht=>h2 c _ (hseg x s c t ht)) (K c) (hK c)
  intro t ht
  have hh := hB x s c t ht
  dsimp [z,v]
  linarith

end PhysicalP7

end

end LTIntRelease.LTInt.P05

