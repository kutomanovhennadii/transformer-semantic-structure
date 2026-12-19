/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.SubstitutionOperatorBudget

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section PortMoments

variable {X S E : Type*} [Fintype X] [DecidableEq X]
  [Fintype S] [DecidableEq S]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Exact physical variance split. The centered conditional residual
-- is orthogonal to the class value under the natural law; under the
-- product law the same cross term vanishes by global centering.

theorem port_mixed_energy_eq (mu : X→ℝ) (sigma : X→S)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (J : S→E) (R Z : X→E)
    (hZ : ∀ x,Z x=J (sigma x)+R x)
    (hR : ∀ s,classAverage sigma mu R s=0) :
    (∑ x,mu x*‖Z x‖^2)=
      (∑ s,classMass sigma mu s*‖J s‖^2)+(∑ x,mu x*‖R x‖^2) ∧
    (∑ y,mu y*∑ x,mu x*‖J (sigma y)+R x‖^2)=
      (∑ x,mu x*‖Z x‖^2) := by
  let p := classMass sigma mu
  let r := residualClassLaw mu sigma (id : X→X)
  let q := residualLaw mu (id : X→X)
  have hp1 : ∑ s,p s=1 := by rw [classMass_total sigma mu,hmu1]
  have hr : ∀ s x,0≤r s x :=
    fun s=>residualClassLaw_nonneg mu sigma id hmu s (hm s)
  have hr1 : ∀ s,∑ x,r s x=1 :=
    fun s=>residualClassLaw_total mu sigma id s (hm s).ne'
  have hr0 : ∀ s,weightedMean (r s) R=0 := by
    intro s
    rw [residualClassLaw_mean]
    exact hR s
  have hR0 : weightedMean mu R=0 := by
    rw [← average_over_classes sigma mu R (fun s=>(hm s).ne')]
    unfold weightedMean
    simp [hR]
  have hq : ∀ x,q x=mu x := by
    intro x
    classical
    simp [q,residualLaw,classMass,classSum]
  have hmix : ∀ x,∑ s,p s*r s x=mu x := by
    intro x
    exact (residualLaw_mixture mu sigma id (fun s=>(hm s).ne') x).trans (hq x)
  have hnat := natural_class_residual_loss_law mu sigma (id : X→X)
    (fun s x=>‖J s+R x‖^2) (fun s=>(hm s).ne')
  unfold naturalClassResidualLoss at hnat
  simp only [weightedMean,smul_eq_mul,id_eq] at hnat
  have hnat' : (∑ x,mu x*‖Z x‖^2)=
      ∑ s,p s*∑ x,r s x*‖J s+R x‖^2 := by
    simp_rw [hZ]
    exact hnat
  have hsplit : (∑ x,mu x*‖Z x‖^2)=
      (∑ s,p s*‖J s‖^2)+(∑ x,mu x*‖R x‖^2) := by
    rw [hnat']
    simp_rw [centered_affine_energy (r _) (hr _) (hr1 _) R (hr0 _)]
    simp only [mul_add,Finset.sum_add_distrib]
    rw [mixture_scalar_integral p mu r hmix (fun x=>‖R x‖^2)]
  refine ⟨hsplit,?_⟩
  rw [hsplit]
  have hprod := independent_donor_recipient_loss mu sigma (id : X→X)
    (fun s x=>‖J s+R x‖^2) (fun s=>(hm s).ne')
  unfold swappedClassResidualLoss at hprod
  simp only [weightedMean,smul_eq_mul,id_eq] at hprod
  rw [hprod]
  simp_rw [centered_affine_energy mu hmu hmu1 R hR0]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hp1,one_mul]

theorem port_components_RMS_le (mu : X→ℝ) (sigma : X→S)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (J : S→E) (R Z : X→E)
    (hZ : ∀ x,Z x=J (sigma x)+R x)
    (hR : ∀ s,classAverage sigma mu R s=0) :
    weightedRMS mu (fun x=>J (sigma x))≤weightedRMS mu Z ∧
    weightedRMS mu R≤weightedRMS mu Z := by
  obtain ⟨hs,_⟩ := port_mixed_energy_eq mu sigma hmu hmu1 hm J R Z hZ hR
  have hj := class_lift_rms sigma mu hmu J
  have hp : ∀ s,0≤classMass sigma mu s := fun s=>(hm s).le
  have hsq : weightedRMS mu Z^2=
      weightedRMS mu (fun x=>J (sigma x))^2+weightedRMS mu R^2 := by
    rw [hj,weightedRMS_sq _ _ hmu,weightedRMS_sq _ _ hp,weightedRMS_sq _ _ hmu]
    exact hs
  constructor <;> nlinarith [weightedRMS_nonneg mu Z,
    weightedRMS_nonneg mu (fun x=>J (sigma x)),weightedRMS_nonneg mu R,
    sq_nonneg (weightedRMS mu R),sq_nonneg (weightedRMS mu (fun x=>J (sigma x)))]

theorem port_mixed_RMS_eq (mu : X→ℝ) (sigma : X→S)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (J : S→E) (R Z : X→E)
    (hZ : ∀ x,Z x=J (sigma x)+R x)
    (hR : ∀ s,classAverage sigma mu R s=0) :
    weightedRMS (fun xy : X×X=>mu xy.1*mu xy.2)
      (fun xy=>J (sigma xy.1)+R xy.2)=weightedRMS mu Z := by
  let p := fun xy : X×X=>mu xy.1*mu xy.2
  let F := fun xy : X×X=>J (sigma xy.1)+R xy.2
  obtain ⟨_,hs⟩ := port_mixed_energy_eq mu sigma hmu hmu1 hm J R Z hZ hR
  have hsq : weightedRMS p F^2=weightedRMS mu Z^2 := by
    rw [weightedRMS_sq p F (fun xy=>mul_nonneg (hmu xy.1) (hmu xy.2)),
      weightedRMS_sq _ _ hmu,Fintype.sum_prod_type]
    calc
      _ = ∑ y,mu y*∑ x,mu x*‖J (sigma y)+R x‖^2 := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [p,F]
        ring
      _ = _ := hs
  nlinarith [weightedRMS_nonneg p F,weightedRMS_nonneg mu Z]

theorem port_max_from_mass (mu : X→ℝ) (F : X→E)
    (m : ℝ) (hm : 0< m) (hmin : ∀ x,m≤ mu x) (x : X) :
    ‖F x‖≤weightedRMS mu F/Real.sqrt m := by
  have hp : ∀ x,0< mu x := fun x=>hm.trans_le (hmin x)
  have h := point_mass_norm_bound mu F hp x
  have hs : Real.sqrt m≤Real.sqrt (mu x) := Real.sqrt_le_sqrt (hmin x)
  have hpos : 0<Real.sqrt m := Real.sqrt_pos.mpr hm
  exact h.trans (div_le_div_of_nonneg_left (weightedRMS_nonneg mu F) hpos hs)

theorem port_natural_mixed_max (mu : X→ℝ) (sigma : X→S)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,0<classMass sigma mu s)
    (m : ℝ) (hm0 : 0< m) (hmin : ∀ x,m≤ mu x)
    (J : S→E) (R Z : X→E)
    (hZ : ∀ x,Z x=J (sigma x)+R x)
    (hR : ∀ s,classAverage sigma mu R s=0) :
    (∀ x,‖Z x‖≤weightedRMS mu Z/Real.sqrt m) ∧
    (∀ x y,‖J (sigma y)+R x‖≤2*weightedRMS mu Z/Real.sqrt m) := by
  have hmu : ∀ x,0≤ mu x := fun x=>hm0.le.trans (hmin x)
  obtain ⟨hj,hr⟩ := port_components_RMS_le mu sigma hmu hmu1 hm J R Z hZ hR
  refine ⟨port_max_from_mass mu Z m hm0 hmin,?_⟩
  intro x y
  have hj' := (port_max_from_mass mu (fun z=>J (sigma z)) m hm0 hmin y).trans
    (div_le_div_of_nonneg_right hj (Real.sqrt_nonneg _))
  have hr' := (port_max_from_mass mu R m hm0 hmin x).trans
    (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _))
  calc
    _ ≤ ‖J (sigma y)‖+‖R x‖ := norm_add_le _ _
    _ ≤ weightedRMS mu Z/Real.sqrt m+weightedRMS mu Z/Real.sqrt m :=
      add_le_add hj' hr'
    _ = _ := by ring

end PortMoments

section HessianBlocks

variable {I E H : Type*} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

-- Each u_i is the actual embedded displacement of port i. Its
-- amplitude can be taken in the port's own norm; no isometry
-- of the chosen global representation is silently assumed.

theorem hessian_block_diagonal_expansion
    (B : E→L[ℝ] (E→L[ℝ] H)) (v : E) (u : I→E)
    (hv : v=∑ i,u i) :
    B v v=∑ i,∑ j,B (u i) (u j) := by
  rw [hv,map_sum]
  simp only [ContinuousLinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm]

theorem hessian_block_diagonal_bound
    (B : E→L[ℝ] (E→L[ℝ] H)) (v : E) (u : I→E)
    (hv : v=∑ i,u i) (K : I→I→ℝ) (a : I→ℝ)
    (hb : ∀ i j,‖B (u i) (u j)‖≤K i j*a i*a j) :
    ‖B v v‖≤∑ i,∑ j,K i j*a i*a j := by
  rw [hessian_block_diagonal_expansion B v u hv]
  calc
    _ ≤ ∑ i,‖∑ j,B (u i) (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ i,∑ j,‖B (u i) (u j)‖ :=
      Finset.sum_le_sum (fun i _=>norm_sum_le _ _)
    _ ≤ _ := Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hb i j))

-- The Taylor remainder uses the actual block bounds throughout the
-- relevant radial segment, not merely the Hessian at the center.

theorem block_second_remainder_on_segment
    (G : E→H) (DG : E→E→L[ℝ] H)
    (DDG : E→E→L[ℝ] (E→L[ℝ] H))
    (z v : E) (u : I→E) (hv : v=∑ i,u i)
    (h1 : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt G (DG (z+t • v)) (z+t • v))
    (h2 : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt DG (DDG (z+t • v)) (z+t • v))
    (K : I→I→ℝ) (hK : ∀ i j,0≤K i j) (a : I→ℝ)
    (ha : ∀ i,0≤a i)
    (hb : ∀ t∈Icc (0:ℝ) 1,∀ i j,
      ‖DDG (z+t • v) (u i) (u j)‖≤K i j*a i*a j) :
    ‖G (z+v)-G z-DG z v‖≤(1/2:ℝ)*∑ i,∑ j,K i j*a i*a j := by
  let M := ∑ i,∑ j,K i j*a i*a j
  have hM : 0≤M := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg
    (fun j _=>mul_nonneg (mul_nonneg (hK i j) (ha i)) (ha j)))
  have hd1 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun t:ℝ=>G (z+t • v)) (DG (z+t • v) v) t :=
    fun t ht=>(h1 t ht).comp_hasDerivAt t (affine_segment_derivative z v t)
  have hd2 : ∀ t∈Icc (0:ℝ) 1,
      HasDerivAt (fun t:ℝ=>DG (z+t • v) v) (DDG (z+t • v) v v) t := by
    intro t ht
    have h := (h2 t ht).comp_hasDerivAt t (affine_segment_derivative z v t)
    exact (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt t h
  let y := G (z+v)-G z-DG z v
  obtain ⟨L,hL,hy⟩ := exists_dual_vector'' ℝ y
  have ht := scalar_second_remainder_upper (fun t=>L (G (z+t • v)))
    (fun t=>L (DG (z+t • v) v)) (fun t=>L (DDG (z+t • v) v v))
    M 1 zero_le_one
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd1 t h))
    (fun t h=>L.hasFDerivAt.comp_hasDerivAt t (hd2 t h))
    (fun t h=>by
      let w := DDG (z+t • v) v v
      have hw : L w ≤ ‖L w‖ := le_abs_self _
      exact hw.trans ((L.le_opNorm w).trans
        ((mul_le_of_le_one_left (norm_nonneg w) hL).trans (hessian_block_diagonal_bound (DDG (z+t • v)) v u hv K a (hb t h)))))
  change L y = ‖y‖ at hy
  change ‖y‖ ≤ _
  rw [← hy]
  simpa [y,map_sub,M,div_eq_mul_inv,mul_comm] using ht

end HessianBlocks

end

end LTIntRelease.LTInt.P05

