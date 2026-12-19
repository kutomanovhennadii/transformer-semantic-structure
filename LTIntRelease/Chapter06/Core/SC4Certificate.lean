/- Formation and reuse of semantic structures.
Related numbered paper statements: 375. -/
import LTIntRelease.Chapter06.Core.ActualPortResource

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators RealInnerProductSpace

noncomputable section

section MinMass

variable {X S : Type*} [Fintype X] [Fintype S] [DecidableEq X] [DecidableEq S]

def repeatedMasses (sigma : X→S) (mu : X→ℝ) : Finset ℝ := by
  classical
  exact (univ.filter (fun s=>∃ x y : X,x≠y ∧ sigma x=s ∧ sigma y=s)).image
    (classMass sigma mu)

def classMinMass (sigma : X→S) (mu : X→ℝ) : ℝ := by
  classical
  exact if h : (repeatedMasses sigma mu).Nonempty then
    (repeatedMasses sigma mu).min' h else 1

def classResourceRho (sigma : X→S) (mu : X→ℝ) : ℝ :=
  Real.sqrt (1-classMinMass sigma mu)

theorem repeatedMass_member (sigma : X→S) (mu : X→ℝ) (x y : X)
    (hne : x≠y) (he : sigma x=sigma y) :
    classMass sigma mu (sigma x)∈repeatedMasses sigma mu := by
  classical
  unfold repeatedMasses
  apply Finset.mem_image.mpr
  exact ⟨sigma x,Finset.mem_filter.mpr ⟨mem_univ _,x,y,hne,rfl,he.symm⟩,rfl⟩

theorem classMinMass_pos_le_one (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) :
    0<classMinMass sigma mu ∧ classMinMass sigma mu≤1 := by
  classical
  unfold classMinMass
  split_ifs with h
  · have hh := Finset.min'_mem _ h
    unfold repeatedMasses at hh
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hh
    change classMass sigma mu s = (repeatedMasses sigma mu).min' h at he
    rw [← he]
    refine ⟨hm s,?_⟩
    rw [← hmu1,← classMass_total sigma mu]
    exact Finset.single_le_sum (fun t _=>(hm t).le) (mem_univ s)
  · norm_num

theorem classMinMass_le_repeated (sigma : X→S) (mu : X→ℝ)
    (x y : X) (hne : x≠y) (he : sigma x=sigma y) :
    classMinMass sigma mu≤classMass sigma mu (sigma x) := by
  classical
  have hh := repeatedMass_member sigma mu x y hne he
  unfold classMinMass
  rw [dif_pos ⟨_,hh⟩]
  exact Finset.min'_le _ _ hh

/- Paper statement 375 (partial). -/
theorem classRho_lt_one (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) :
    0≤classResourceRho sigma mu ∧ classResourceRho sigma mu<1 := by
  obtain ⟨hp,hp1⟩ := classMinMass_pos_le_one sigma mu hmu1 hm
  unfold classResourceRho
  have hs := Real.sq_sqrt (sub_nonneg.mpr hp1)
  exact ⟨Real.sqrt_nonneg _,by nlinarith [Real.sqrt_nonneg (1-classMinMass sigma mu)]⟩

theorem class_kernel_budget (sigma : X→S) (mu : X→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s) :
    let p := classMinMass sigma mu
    let k := p⁻¹-1
    0≤k ∧ (∀ x y,x≠y→basisKernel (classFrame sigma mu) x y≤k) ∧
      Real.sqrt (k/(1+k))=classResourceRho sigma mu := by
  dsimp
  obtain ⟨hp,hp1⟩ := classMinMass_pos_le_one sigma mu hmu1 hm
  let p := classMinMass sigma mu
  have hk : 0≤p⁻¹-1 := by
    have h : 1≤p⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hp).mpr (by simpa using hp1)
    linarith
  refine ⟨hk,?_,?_⟩
  · intro x y hne
    exact full_class_kernel_offdiag sigma mu hmu1 hm p hp hp1
      (classMinMass_le_repeated sigma mu) x y hne
  · unfold classResourceRho
    change Real.sqrt ((p⁻¹-1)/(1+(p⁻¹-1)))=Real.sqrt (1-p)
    congr 1
    have hh : 1+(p⁻¹-1)=p⁻¹ := by ring
    rw [hh]
    field_simp [hp.ne']
    <;> ring

end MinMass

section DirectBound

variable {X S C I E H K : Type*}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem pair_mean_RMS_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (mu : X→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (F : X→X→V) :
    weightedRMS mu (fun x=>weightedMean mu (F x))≤
      weightedRMS (fun z : X×X=>mu z.1*mu z.2) (fun z=>F z.1 z.2) := by
  let q : X×X→ℝ := fun z=>mu z.1*mu z.2
  have hq : ∀ z,0≤q z := fun z=>mul_nonneg (hmu z.1) (hmu z.2)
  have hs : weightedRMS mu (fun x=>weightedMean mu (F x))^2≤
      weightedRMS q (fun z=>F z.1 z.2)^2 := by
    rw [weightedRMS_sq mu _ hmu,weightedRMS_sq q _ hq,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro x hx
    have hh := weighted_mean_jensen_sq mu hmu hmu1 (F x)
    rw [weightedRMS_sq mu _ hmu] at hh
    apply (mul_le_mul_of_nonneg_left hh (hmu x)).trans
    rw [Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro y hy
    dsimp [q]
    ring
  nlinarith [weightedRMS_nonneg mu (fun x=>weightedMean mu (F x)),
    weightedRMS_nonneg q (fun z=>F z.1 z.2)]

-- Independent-recipient bound. No residual-free mixed
-- argument is required: both recipients are genuine admissible states.

/- Paper statement 375 (partial). -/
theorem actual_content_residual_bound {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (P : I→E→ₗ[ℝ] K) (LR : I→ℝ) (hLR : ∀ i,0≤LR i)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hLip : ∀ t x y,‖observedMixed M nu t x-observedMixed M nu t y‖≤
      ∑ i,LR i*‖P i (M.residual x)-P i (M.residual y)‖) :
    ‖naturalContent M mu nu-valueContent M mu nu‖≤2*portResidualPrice M mu P LR := by
  let pi := classMass sigma mu
  let F := fun x=>contextCentered nu (naturalResponse M x)
  let G := fun x=>meanResponse M mu nu (some (sigma x))
  let r := fun i x=>P i (M.residual x)
  have hp : ∑ s,pi s=1 := by rw [show pi=classMass sigma mu from rfl,classMass_total,hmu1]
  have he : naturalContent M mu nu-valueContent M mu nu=
      weightedL2 pi (weightedCenter pi (classAverage sigma mu (fun x=>F x-G x))) := by
    unfold naturalContent valueContent
    rw [← weightedL2_sub]
    apply congrArg (weightedL2 pi)
    funext s
    rw [← weighted_center_sub]
    apply congrArg (fun q => weightedCenter pi q s)
    funext t
    rw [classAverage_sub]
    have hh := classAverage_class_function sigma mu
      (fun s=>meanResponse M mu nu (some s)) t (hm t).ne'
    change classAverage sigma mu G t= _ at hh
    rw [hh]
  rw [he]
  change weightedRMS pi (weightedCenter pi (classAverage sigma mu (fun x=>F x-G x)))≤_
  apply (weighted_center_contraction pi (fun s=>(hm s).le) hp _).trans
  apply (conditional_average_contraction sigma mu _ hmu hm).trans
  let D := fun x y=>observedMixed M nu (some (sigma x)) x-
    observedMixed M nu (some (sigma x)) y
  have hmean : (fun x=>F x-G x)=fun x=>weightedMean mu (D x) := by
    funext x
    have hf : F x=observedMixed M nu (some (sigma x)) x := by
      unfold F observedMixed
      apply congrArg (contextCentered nu)
      funext c
      exact (mixed_natural_diagonal M x c).symm
    rw [hf]
    unfold G meanResponse D weightedMean
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hmu1,one_smul]
  rw [hmean]
  apply (pair_mean_RMS_bound mu hmu hmu1 D).trans
  have hb := weightedRMS_port_bound (fun z : X×X=>mu z.1*mu z.2)
    (fun z=>mul_nonneg (hmu z.1) (hmu z.2)) LR hLR
    (fun i z=>r i z.1-r i z.2) (fun z=>D z.1 z.2)
    (fun z=>hLip (some (sigma z.1)) z.1 z.2)
  apply hb.trans
  have hr : ∀ i,weightedMean mu (r i)=0 := by
    intro i
    change weightedMean mu (fun x=>P i (M.residual x))=0
    rw [weightedMean_linear,zero_class_average_mean sigma mu M.residual
      (fun s=>(hm s).ne') hR,map_zero]
  simp_rw [pairRMS_center mu hmu hmu1 (r _)]
  have hz : ∀ i,weightedCenter mu (r i)=r i := by
    intro i
    funext x
    simp [weightedCenter,hr i]
  simp_rw [hz]
  unfold portResidualPrice totalResidualPrice residualPortPrice
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hs : Real.sqrt 2≤(2:ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [mul_le_mul_of_nonneg_right hs
      (mul_nonneg (hLR i) (weightedRMS_nonneg mu (r i)))]

end DirectBound

section SC4

variable {X S C I E H K : Type*}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def actualMaxRegeneration {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) : ℝ :=
  Finset.univ.sup' (show (Finset.univ : Finset (Option S)).Nonempty from ⟨none,mem_univ _⟩)
    (actualRegeneration M mu nu)

/- Paper statement 375 (partial). -/
theorem actualMaxRegeneration_le {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (B : ℝ)
    (h : ∀ t,actualRegeneration M mu nu t≤B) :
    actualMaxRegeneration M mu nu≤B := by
  unfold actualMaxRegeneration
  exact Finset.sup'_le _ _ (fun t _=>h t)

-- One fixed physical partition, two independent variation
-- contracts. Economic ideality is used ONLY through C=a.

/- Paper statement 375 (partial). -/
theorem actual_SC4_resource_certificate {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0< mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (P : I→E→ₗ[ℝ] K) (LJ LR : I→ℝ)
    (hLJ : ∀ i,0≤LJ i) (hLR : ∀ i,0≤LR i)
    (hJ : weightedMean (classMass sigma mu) (fun s=>M.value (some s))=0)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hLipJ : ∀ t u x,‖observedMixed M nu t x-observedMixed M nu u x‖≤
      ∑ i,LJ i*‖P i (M.value t)-P i (M.value u)‖)
    (hLipR : ∀ t x y,‖observedMixed M nu t x-observedMixed M nu t y‖≤
      ∑ i,LR i*‖P i (M.residual x)-P i (M.residual y)‖) :
    let rho := classResourceRho sigma mu
    let B := portResidualPrice M mu P LR
    let b := portValuePrice M mu P LJ
    let cost := b+B
    let a := ‖naturalContent M mu nu‖
    let av := ‖valueContent M mu nu‖
    let cN := Real.sqrt ((Fintype.card S:ℝ)-1)
    let sigN := min 2 (rho*cN)
    (∀ t,actualRegeneration M mu nu t≤rho*B) ∧
    regenerationHat (classMass sigma mu) (actualClassTable M mu nu)≤rho*cN*B ∧
    ‖naturalContent M mu nu-valueContent M mu nu‖≤sigN*B ∧
    av≤b ∧
    (0<rho→max av (a-actualRegeneration M mu nu none)+
      actualMaxRegeneration M mu nu/rho≤cost) ∧
    B≤(cost-a)/(1-rho) ∧
    (∀ t,actualRegeneration M mu nu t≤rho*((cost-a)/(1-rho))) ∧
    a-sigN*((cost-a)/(1-rho))≤av ∧
    (cost=a→B=0 ∧ ∀ t,actualRegeneration M mu nu t=0) := by
  dsimp
  let rho := classResourceRho sigma mu
  let B := portResidualPrice M mu P LR
  let b := portValuePrice M mu P LJ
  let a := ‖naturalContent M mu nu‖
  let av := ‖valueContent M mu nu‖
  let cN := Real.sqrt ((Fintype.card S:ℝ)-1)
  let sigN := min 2 (rho*cN)
  obtain ⟨hr0,hr1⟩ := classRho_lt_one sigma mu hmu1 hm
  have hB : 0≤B := Finset.sum_nonneg
    (fun i _=>mul_nonneg (hLR i) (weightedRMS_nonneg mu (fun x=>P i (M.residual x))))
  obtain ⟨hk,hK,hrho⟩ := class_kernel_budget sigma mu hmu1 hm
  have hregen := actual_resource_regeneration M mu nu hmu hmu1 hm P LR hLR hR hLipR
    ((classMinMass sigma mu)⁻¹-1) hk hK
  rw [hrho] at hregen
  have hp : ∑ s,classMass sigma mu s=1 := by rw [classMass_total sigma mu,hmu1]
  have hhat := (max_regeneration_rms (classMass sigma mu) hm hp
    (actualClassTable M mu nu) (rho*B) (mul_nonneg hr0 hB)
    (fun s=>by rw [← natural_regeneration_eq M mu nu s]; exact hregen (some s))).2
  have hhat' : regenerationHat (classMass sigma mu) (actualClassTable M mu nu)≤rho*cN*B := by
    change _≤rho*cN*B
    convert hhat using 1
    ring
  have hdiff1 := (actual_sc1_content_norm M mu nu hmu1 hm).trans hhat'
  have hdiff2 := actual_content_residual_bound M mu nu (fun x=>(hmu x).le)
    hmu1 hm P LR hLR hR hLipR
  have hdiff : ‖naturalContent M mu nu-valueContent M mu nu‖≤sigN*B := by
    change _≤ min 2 (rho*cN)*B
    rw [min_mul_of_nonneg _ _ hB]
    exact le_min hdiff2 hdiff1
  have hv := actual_resource_value M mu nu (fun x=>(hmu x).le) hmu1 hm P LJ hLJ hJ hLipJ
  have hdel := actual_resource_deletion M mu nu (fun x=>(hmu x).le) hmu1 hm P LJ hLJ hLipJ
  have hread : a-actualRegeneration M mu nu none≤b := by
    have ht := norm_add_le (naturalContent M mu nu-fixedContent M mu nu none)
      (fixedContent M mu nu none)
    rw [sub_add_cancel,fixedContent_norm] at ht
    linarith
  have ha : a≤b+rho*B := by linarith [hregen none]
  have hbudget : B≤(b+B-a)/(1-rho) := resource_slack a b B rho hr1 ha
  have hs : 0≤sigN := le_min (by norm_num) (mul_nonneg hr0 (Real.sqrt_nonneg _))
  refine ⟨hregen,hhat',hdiff,hv,?_,hbudget,?_,?_,?_⟩
  · intro hpos
    exact double_cost_lower a av b B rho (actualRegeneration M mu nu none)
      (actualMaxRegeneration M mu nu) hpos hv hread
      (actualMaxRegeneration_le M mu nu _ hregen)
  · intro t
    exact (hregen t).trans (mul_le_mul_of_nonneg_left hbudget hr0)
  · have hh := value_norm_lower (naturalContent M mu nu) (valueContent M mu nu)
    linarith [mul_le_mul_of_nonneg_left hbudget hs]
  · intro he
    have hz : B=0 := economic_zero_regeneration a b B rho hB hr1 he.symm ha
    refine ⟨hz,?_⟩
    intro t
    have ht := hregen t
    rw [show portResidualPrice M mu P LR=0 from hz,mul_zero] at ht
    exact le_antisymm ht (weightedRMS_nonneg _ _)

end SC4

end

end LTIntRelease.LTInt.P05

