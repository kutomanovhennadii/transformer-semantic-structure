/- Formation and reuse of semantic structures.
In the paper: Sections 5.3, 5.5, 6.8.
Related paper statements: Proposition 468, Theorem 499, Proposition 654. -/
import LTIntRelease.Chapter06.Core.ClassKernel

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section MixedDomain
variable {I K H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup K] [NormedAddCommGroup H]

def portPatch (s : Finset I) (a b : I→K) (i : I) : K :=
  if i∈s then a i else b i

-- Derive the simultaneous variation bound from the actual independent
-- one-port contracts. Every intermediate state has a feasibility proof.
theorem admissible_port_telescope (D : Set (I→K)) (F : D→H)
    (L : I→ℝ) (a b : D)
    (hpatch : ∀ s,portPatch s a.val b.val∈D)
    (hstep : ∀ (u v : D) i,(∀ j,j≠i→u.val j=v.val j)→
      ‖F u-F v‖≤L i*‖u.val i-v.val i‖) :
    ‖F a-F b‖≤∑ i,L i*‖a.val i-b.val i‖ := by
  classical
  let W : Finset I→D := fun s=>⟨portPatch s a.val b.val,hpatch s⟩
  have h0 : W ∅=b := by
    apply Subtype.ext
    funext i
    simp [W,portPatch]
  have h1 : W univ=a := by
    apply Subtype.ext
    funext i
    simp [W,portPatch]
  have hs : ∀ s,‖F (W s)-F b‖≤∑ i∈s,L i*‖a.val i-b.val i‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih =>
      have hcoord : ∀ j,j≠i→(W (insert i s)).val j=(W s).val j := by
        intro j hne
        simp [W,portPatch,hne]
      have hchange := hstep (W (insert i s)) (W s) i hcoord
      have he : (W (insert i s)).val i=a.val i := by simp [W,portPatch]
      have hf : (W s).val i=b.val i := by simp [W,portPatch,hi]
      rw [he,hf] at hchange
      have ht : F (W (insert i s))-F b=
          (F (W (insert i s))-F (W s))+(F (W s)-F b) := by abel
      rw [ht,Finset.sum_insert hi]
      exact (norm_add_le _ _).trans (add_le_add hchange ih)
  simpa [h1] using hs univ

end MixedDomain

section RMS
variable {X I H : Type*} [Fintype X] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem weighted_mean_norm_le (p : X→ℝ) (hp : ∀ x,0≤p x) (f : X→H) :
    ‖weightedMean p f‖≤∑ x,p x*‖f x‖ := by
  unfold weightedMean
  calc
    _ ≤ ∑ x,‖p x • f x‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg, hp]

theorem weightedRMS_norm_table (p : X→ℝ) (hp : ∀ x,0≤p x) (f : X→H) :
    weightedRMS p (fun x=>‖f x‖)=weightedRMS p f := by
  have he : weightedRMS p (fun x=>‖f x‖)^2=weightedRMS p f^2 := by
    rw [weightedRMS_sq p _ hp,weightedRMS_sq p f hp]
    simp [Real.norm_eq_abs,abs_of_nonneg,norm_nonneg]
  nlinarith [weightedRMS_nonneg p (fun x=>‖f x‖),weightedRMS_nonneg p f]

theorem weighted_mean_norm_le_rms (p : X→ℝ) (hp : ∀ x,0≤p x)
    (hp1 : ∑ x,p x=1) (f : X→H) :
    ∑ x,p x*‖f x‖≤weightedRMS p f := by
  have hh := weighted_mean_jensen_sq p hp hp1 (fun x=>‖f x‖)
  rw [weightedRMS_norm_table p hp f] at hh
  have hnon : 0≤∑ x,p x*‖f x‖ :=
    Finset.sum_nonneg (fun x _=>mul_nonneg (hp x) (norm_nonneg _))
  change ‖weightedMean p (fun x=>‖f x‖)‖^2≤_ at hh
  simp [weightedMean,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hnon] at hh
  nlinarith [weightedRMS_nonneg p f]

theorem weightedRMS_const_smul (p : X→ℝ) (c : ℝ) (f : X→H) :
    weightedRMS p (fun x=>c • f x)=|c| *weightedRMS p f := by
  classical
  unfold weightedRMS
  change ‖weightedL2 p (c • f)‖=_
  rw [weightedL2_linear_smul,norm_smul,Real.norm_eq_abs]

theorem weightedRMS_finite_sum (p : X→ℝ) (f : I→X→H) :
    weightedRMS p (fun x=>∑ i,f i x)≤∑ i,weightedRMS p (f i) := by
  classical
  let T := weightedL2Map (H:=H) p
  have he : (fun x=>∑ i,f i x) = ∑ i,f i := by funext x; simp [Finset.sum_apply]
  rw [he]
  change ‖T (∑ i,f i)‖≤∑ i,‖T (f i)‖
  rw [map_sum]
  exact norm_sum_le _ _

theorem weightedRMS_port_bound (p : X→ℝ) (hp : ∀ x,0≤p x)
    (L : I→ℝ) (hL : ∀ i,0≤L i) (r : I→X→H) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (f : X→K)
    (h : ∀ x,‖f x‖≤∑ i,L i*‖r i x‖) :
    weightedRMS p f≤∑ i,L i*weightedRMS p (r i) := by
  let g : I→X→ℝ := fun i x=>L i*‖r i x‖
  have hnon : ∀ x,0≤∑ i,g i x :=
    fun x=>Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (norm_nonneg _))
  have hh : weightedRMS p (fun x=>‖f x‖)≤weightedRMS p (fun x=>∑ i,g i x) := by
    apply weightedRMS_sq_mono p hp
    intro x
    simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (f x)),abs_of_nonneg (hnon x),g] using h x
  rw [weightedRMS_norm_table p hp f] at hh
  apply hh.trans
  apply (weightedRMS_finite_sum p g).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  change weightedRMS p (fun x=>L i • ‖r i x‖)=_
  rw [weightedRMS_const_smul,abs_of_nonneg (hL i),weightedRMS_norm_table p hp]

-- Convert pair RMS to centered RMS with the exact sqrt(2) factor.
/- Paper: Proposition 468 "Functional variability of realizations" (Section 5.3);
   Theorem 499 "Natural joint contrast" (Section 5.5). -/
theorem pairRMS_center (p : X→ℝ) (hp : ∀ x,0≤p x) (hp1 : ∑ x,p x=1)
    (f : X→H) :
    weightedRMS (fun z : X×X=>p z.1*p z.2) (fun z=>f z.1-f z.2)=
      Real.sqrt 2*weightedRMS p (weightedCenter p f) := by
  classical
  let q : X×X→ℝ := fun z=>p z.1*p z.2
  have hq : ∀ z,0≤q z := fun z=>mul_nonneg (hp z.1) (hp z.2)
  have he : weightedRMS q (fun z=>f z.1-f z.2)^2=
      (Real.sqrt 2*weightedRMS p (weightedCenter p f))^2 := by
    rw [weightedRMS_sq q _ hq,Fintype.sum_prod_type]
    change pairEnergy p f=_
    rw [pair_energy_variance p hp hp1 f,mul_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),
      weightedRMS_sq p _ hp]
  nlinarith [weightedRMS_nonneg q (fun z=>f z.1-f z.2),
    mul_nonneg (Real.sqrt_nonneg 2) (weightedRMS_nonneg p (weightedCenter p f))]

theorem centered_response_port_bound (p : X→ℝ) (hp : ∀ x,0≤p x)
    (hp1 : ∑ x,p x=1) (L : I→ℝ) (hL : ∀ i,0≤L i)
    (j : I→X→H) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (f : X→K) (hj : ∀ i,weightedMean p (j i)=0)
    (h : ∀ x y,‖f x-f y‖≤∑ i,L i*‖j i x-j i y‖) :
    weightedRMS p (weightedCenter p f)≤∑ i,L i*weightedRMS p (j i) := by
  have hh := weightedRMS_port_bound (fun z : X×X=>p z.1*p z.2)
    (fun z=>mul_nonneg (hp z.1) (hp z.2)) L hL
    (fun i z=>j i z.1-j i z.2) (fun z=>f z.1-f z.2) (fun z=>h z.1 z.2)
  rw [pairRMS_center p hp hp1 f] at hh
  simp_rw [pairRMS_center p hp hp1 (j _)] at hh
  have hz : ∀ i,weightedCenter p (j i)=j i := by
    intro i
    funext x
    simp [weightedCenter,hj i]
  simp_rw [hz] at hh
  have he : (∑ i,L i*(Real.sqrt 2*weightedRMS p (j i)))=
      Real.sqrt 2*(∑ i,L i*weightedRMS p (j i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he] at hh
  exact le_of_mul_le_mul_left hh (Real.sqrt_pos.2 (by norm_num : 0<(2:ℝ)))

end RMS

section ActualResource
variable {X S C I E H K : Type*}
  [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- Port projections are those of the declared physical partition.
-- The Lipschitz hypotheses are consequences of the independently
-- admissible actual substitutions, by admissible_port_telescope.
-- J and R are not fitted from the outcome of a deletion.
def portValuePrice {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (P : I→E→ₗ[ℝ] K) (LJ : I→ℝ) : ℝ :=
  ∑ i,LJ i*weightedRMS (classMass sigma mu) (fun s=>P i (M.value (some s)))

def portResidualPrice {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (P : I→E→ₗ[ℝ] K) (LR : I→ℝ) : ℝ :=
  totalResidualPrice mu LR (fun i x=>P i (M.residual x))

/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem actual_resource_regeneration {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0< mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (P : I→E→ₗ[ℝ] K) (LR : I→ℝ) (hLR : ∀ i,0≤LR i)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (hLip : ∀ t x y,‖observedMixed M nu t x-observedMixed M nu t y‖≤
      ∑ i,LR i*‖P i (M.residual x)-P i (M.residual y)‖)
    (k : ℝ) (hk : 0≤k)
    (hK : ∀ x y,x≠y→basisKernel (classFrame sigma mu) x y≤k) :
    ∀ t,actualRegeneration M mu nu t≤
      Real.sqrt (k/(1+k))*portResidualPrice M mu P LR := by
  intro t
  have hc : ∀ i s,classAverage sigma mu (fun x=>P i (M.residual x)) s=0 := by
    intro i s
    rw [classAverage_linear sigma mu M.residual (P i) s,hR s,map_zero]
  exact full_class_resource_bound sigma mu hmu hmu1 hm LR hLR
    (fun i x=>P i (M.residual x)) hc (observedMixed M nu t) (hLip t) k hk hK

-- Average over the SAME recipient law, then over donor classes.
/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem actual_resource_value {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (P : I→E→ₗ[ℝ] K) (LJ : I→ℝ) (hLJ : ∀ i,0≤LJ i)
    (hJ : weightedMean (classMass sigma mu) (fun s=>M.value (some s))=0)
    (hLip : ∀ t u x,‖observedMixed M nu t x-observedMixed M nu u x‖≤
      ∑ i,LJ i*‖P i (M.value t)-P i (M.value u)‖) :
    ‖valueContent M mu nu‖≤portValuePrice M mu P LJ := by
  let pi := classMass sigma mu
  let j := fun i s=>P i (M.value (some s))
  have hp : ∑ s,pi s=1 := by rw [show pi=classMass sigma mu from rfl,classMass_total,hmu1]
  have hj : ∀ i,weightedMean pi (j i)=0 := by
    intro i
    change weightedMean pi (fun s=>P i (M.value (some s)))=0
    rw [weightedMean_linear,hJ,map_zero]
  have hb : ∀ s t,‖meanResponse M mu nu (some s)-meanResponse M mu nu (some t)‖≤
      ∑ i,LJ i*‖j i s-j i t‖ := by
    intro s t
    unfold meanResponse
    have he : weightedMean mu (observedMixed M nu (some s))-
        weightedMean mu (observedMixed M nu (some t))=
        weightedMean mu (fun x=>observedMixed M nu (some s) x-observedMixed M nu (some t) x) := by
      unfold weightedMean
      simp [smul_sub,Finset.sum_sub_distrib]
    rw [he]
    apply (weighted_mean_norm_le mu hmu _).trans
    calc
      _ ≤ ∑ x,mu x*(∑ i,LJ i*‖j i s-j i t‖) :=
        Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hLip (some s) (some t) x) (hmu x))
      _ = _ := by rw [← Finset.sum_mul,hmu1,one_mul]
  exact centered_response_port_bound pi (fun s=>(hm s).le) hp LJ hLJ j
    (fun s=>meanResponse M mu nu (some s)) hj hb

-- Actual natural/deletion difference, before comparing its
-- projected norm with the value-only contribution.
/- Paper: Proposition 654 "Simultaneous payment for two ways of reading" (Section 6.8). -/
theorem actual_resource_deletion {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (P : I→E→ₗ[ℝ] K) (LJ : I→ℝ) (hLJ : ∀ i,0≤LJ i)
    (hLip : ∀ t u x,‖observedMixed M nu t x-observedMixed M nu u x‖≤
      ∑ i,LJ i*‖P i (M.value t)-P i (M.value u)‖) :
    ‖naturalContent M mu nu-fixedContent M mu nu none‖≤portValuePrice M mu P LJ := by
  let pi := classMass sigma mu
  let F := fun x=>contextCentered nu (naturalResponse M x)-observedMixed M nu none x
  have hp : ∑ s,pi s=1 := by rw [show pi=classMass sigma mu from rfl,classMass_total,hmu1]
  have he : naturalContent M mu nu-fixedContent M mu nu none=
      weightedL2 pi (weightedCenter pi (classAverage sigma mu F)) := by
    unfold naturalContent fixedContent classResponse
    rw [← weightedL2_sub]
    apply congrArg (weightedL2 pi)
    funext s
    rw [← weighted_center_sub]
    congr 1
    funext t
    exact (classAverage_sub sigma mu _ _ t).symm
  rw [he]
  change weightedRMS pi (weightedCenter pi (classAverage sigma mu F))≤_
  apply (weighted_center_contraction pi (fun s=>(hm s).le) hp (classAverage sigma mu F)).trans
  apply (conditional_average_contraction sigma mu F hmu hm).trans
  have h : ∀ x,‖F x‖≤∑ i,LJ i*‖P i (M.value (some (sigma x)))‖ := by
    intro x
    dsimp [F]
    have he : naturalResponse M x=mixedResponse M (some (sigma x)) x :=
      funext (fun c=>(mixed_natural_diagonal M x c).symm)
    rw [he]
    change ‖observedMixed M nu (some (sigma x)) x-observedMixed M nu none x‖≤_
    have hh := hLip (some (sigma x)) none x
    simpa [M.neutral,map_zero,sub_zero] using hh
  have hh := weightedRMS_port_bound mu hmu LJ hLJ
    (fun i x=>P i (M.value (some (sigma x)))) F h
  unfold portValuePrice
  have lift (i : I) := class_lift_rms sigma mu hmu (fun s => P i (M.value (some s)))
  simp_rw [lift] at hh
  exact hh

end ActualResource
end
end LTIntRelease.LTInt.P05
