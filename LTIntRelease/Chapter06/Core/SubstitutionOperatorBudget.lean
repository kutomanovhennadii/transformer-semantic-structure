/- Formation and reuse of semantic structures.
In the paper: Section 6.7.
Related paper statements: Lemma 647, Theorem 649. -/
import LTIntRelease.Chapter06.Core.DirectionalSubstitution

namespace LTIntRelease.LTInt.P05

open Finset Set

open scoped BigOperators RealInnerProductSpace

noncomputable section

section PhysicalAssembly

variable {X S C I E H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Class-mass and donor-example averages give exactly the same full
-- product RMS, with the context norm computed before averaging.

theorem actual_donor_class_RMS {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hm : ∀ s,0<classMass sigma mu s) :
    weightedRMS mu (fun x=>weightedL2 (classMass sigma mu)
      (fun s=>weightedL2 nu (fun c=>mixedResponse M (some s) x c-target s c)))=
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2) := by
  let p := classMass sigma mu
  let F := fun x s c=>mixedResponse M (some s) x c-target s c
  have hp : ∀ s,0≤p s := fun s=>(hm s).le
  have hs : weightedRMS mu (fun x=>weightedL2 p
        (fun s=>weightedL2 nu (F x s)))^2=
      ∑ y,mu y*∑ x,mu x*∑ c,nu c*‖F x (sigma y) c‖^2 := by
    rw [weightedRMS_sq _ _ hmu]
    have hrow : ∀ x,‖weightedL2 p (fun s=>weightedL2 nu (F x s))‖^2=
        ∑ s,p s*∑ c,nu c*‖F x s c‖^2 := by
      intro x
      change weightedRMS p (fun s=>weightedL2 nu (F x s))^2=_
      rw [weightedRMS_sq _ _ hp]
      apply Finset.sum_congr rfl
      intro s hs
      change p s*weightedRMS nu (F x s)^2=_
      rw [weightedRMS_sq _ _ hn]
    simp_rw [hrow]
    have hclass : ∀ x,(∑ s,p s*∑ c,nu c*‖F x s c‖^2)=
        ∑ y,mu y*∑ c,nu c*‖F x (sigma y) c‖^2 := by
      intro x
      exact (classSum_mul_right sigma mu (fun s=>∑ c,nu c*‖F x s c‖^2)).symm
    simp_rw [hclass,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [← hs,Real.sqrt_sq (weightedRMS_nonneg mu _)]

-- Physical form: the remainder bound has already been derived on the
-- actual admissible segments in actual_P7_directional_remainder.

/- Paper: Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_P7_regeneration {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (h : I→X→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hJ : weightedMean (classMass sigma mu) (fun s=>M.value (some s))=0)
    (A : X→C→E→ₗ[ℝ] H)
    (K : C→ℝ) (hK : ∀ c,0≤K c)
    (hr : ∀ x s c,‖mixedResponse M (some s) x c-mixedResponse M none x c-
      A x c (M.value (some s))‖≤K c*‖M.value (some s)‖^2/2) :
    weightedRMS mu (directionalProjection mu h nu (mixedResponse M none))≤
      Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
        ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)+
      Real.sqrt (∑ c,nu c*(K c)^2)*
        (∑ s,classMass sigma mu s*‖M.value (some s)‖^2)/2 := by
  let p := classMass sigma mu
  have hp1 : ∑ s,p s=1 := by rw [classMass_total sigma mu,hmu1]
  have hb := substitution_P7_projection mu p nu h hmu hmu1
    (fun s=>(hm s).le) hp1 hn hn1 hc ho
    (fun s=>M.value (some s)) hJ (mixedResponse M none)
    (fun x s c=>mixedResponse M (some s) x c) target A K hK hr
  rw [actual_donor_class_RMS M mu nu target hmu hn hm] at hb
  exact hb

-- The two estimates use the identical affine remainder, and the budgets
-- here are norms of the natural and mixed physical response tables.

/- Paper: Lemma 647 "Common affine approximation" (Section 6.7);
   Theorem 649 "Substitution for an individual recipient" (Section 6.7). -/
theorem actual_P051 {sigma : X→S}
    (M : MarkedMix (C:=C) (E:=E) (H:=H) sigma)
    (mu : X→ℝ) (nu : C→ℝ) (target : S→C→H)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hm : ∀ s,0<classMass sigma mu s)
    (hR : ∀ s,classAverage sigma mu M.residual s=0)
    (b : C→H) (L : C→E→ₗ[ℝ] H) (N B : ℝ)
    (hN : Real.sqrt (∑ x,mu x*∑ c,nu c*
      ‖naturalResponse M x c-(b c+L c (M.actual x))‖^2)≤N)
    (hB : Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
      ‖mixedResponse M (some (sigma y)) x c-
        (b c+L c (M.z0+M.value (some (sigma y))+M.residual x))‖^2)≤B) :
    Real.sqrt (∑ y,mu y*∑ x,mu x*∑ c,nu c*
        ‖mixedResponse M (some (sigma y)) x c-target (sigma y) c‖^2)≤
      Real.sqrt (∑ x,mu x*∑ c,nu c*‖naturalResponse M x c-target (sigma x) c‖^2)+N+B := by
  let R := residualIndex M.residual
  let p := classMass sigma mu
  let q := residualLaw mu R
  let r := residualClassLaw mu sigma R
  let rho := actualAffineRemainder M b L
  let F := fun s d c=>actualSubstitutionRead M s d c-target s c
  have hp1 : ∑ s,p s=1 := by rw [classMass_total sigma mu,hmu1]
  obtain ⟨hNat,hSwap⟩ := actual_substitution_norms M mu nu target hmu hn hm
  obtain ⟨hrN,hrB⟩ := actual_remainder_norms M mu nu b L hmu hn hm
  obtain ⟨hq0,hr0⟩ := actual_residual_centered_laws sigma mu M.residual
    (fun s=>(hm s).ne') hR
  have hd : ∀ s d c,F s d c=
      (b c+L c (M.z0+M.value (some s))-target s c)+L c d.val+rho s d c := by
    intro s d c
    dsimp [F,rho,actualAffineRemainder]
    rw [map_add (L c) (M.z0+M.value (some s)) d.val]
    abel
  rw [hNat,hSwap]
  exact substitution_P051 p q r nu (fun s=>(hm s).le) hp1
    (residualLaw_nonneg mu R hmu) (residualLaw_total mu R hmu1)
    (fun s=>residualClassLaw_nonneg mu sigma R hmu s (hm s))
    (fun s=>residualClassLaw_total mu sigma R s (hm s).ne') hn
    (residualLaw_mixture mu sigma R (fun s=>(hm s).ne'))
    Subtype.val hq0 hr0
    (fun s c=>b c+L c (M.z0+M.value (some s))-target s c) L F rho hd N B
    (hrN.trans_le hN) (hrB.trans_le hB)

end PhysicalAssembly

section OperatorBudget

variable {X C I H : Type*} [Fintype X] [Fintype C] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Per-context Minkowski before the outer context norm: retains
-- the coupled K_ij(c) budget rather than summing separate context norms.

theorem block_remainder_RMS_bound
    (mu : X→ℝ) (nu : C→ℝ) (hm : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (K : I→I→C→ℝ) (hK : ∀ i j c,0≤K i j c)
    (v : I→X→ℝ) (hv : ∀ i x,0≤v i x)
    (R : X→C→H)
    (hb : ∀ x c,‖R x c‖≤(1/2:ℝ)*∑ i,∑ j,K i j c*v i x*v j x) :
    weightedRMS nu (fun c=>weightedL2 mu (fun x=>R x c))≤
      (1/2:ℝ)*weightedRMS nu (fun c=>∑ i,∑ j,K i j c*
        weightedRMS mu (fun x=>v i x*v j x)) := by
  let B := fun c=>∑ i,∑ j,K i j c*weightedRMS mu (fun x=>v i x*v j x)
  have hB : ∀ c,0≤B c := fun c=>Finset.sum_nonneg
    (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg (hK i j c) (weightedRMS_nonneg _ _)))
  have hrow : ∀ c,weightedRMS mu (fun x=>R x c)≤(1/2:ℝ)*B c := by
    intro c
    let k : I×I→ℝ := fun ij=>K ij.1 ij.2 c/2
    let z : I×I→X→ℝ := fun ij x=>v ij.1 x*v ij.2 x
    have h := weightedRMS_port_bound mu hm k
      (fun ij=>div_nonneg (hK ij.1 ij.2 c) (by norm_num)) z
      (fun x=>R x c) (fun x=>by
        have hEq : (∑ ij:I×I,k ij*‖z ij x‖)=
            (1/2:ℝ)*∑ i,∑ j,K i j c*v i x*v j x := by
          rw [Fintype.sum_prod_type,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [k,z,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hv i x) (hv j x))]
          ring
        rw [hEq]
        exact hb x c)
    apply h.trans
    apply le_of_eq
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [k,z,B]
    ring
  have hh : weightedRMS nu (fun c=>weightedL2 mu (fun x=>R x c)) ≤
      weightedRMS nu (fun c=>(1/2:ℝ)*B c) := by
    apply (sq_le_sq₀ (weightedRMS_nonneg _ _) (weightedRMS_nonneg _ _)).mp
    rw [weightedRMS_sq _ _ hn,weightedRMS_sq _ _ hn]
    apply Finset.sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (hn c)
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (hB c))]
    exact hrow c
  change _≤weightedRMS nu (fun c=>(1/2:ℝ) • B c) at hh
  rw [weightedRMS_const_smul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))] at hh
  exact hh

-- Max/RMS estimate for a product of port amplitudes. Applies to
-- the natural table and to the mixed table with their own weights.

theorem product_moment_max_RMS
    (mu : X→ℝ) (hm : ∀ x,0≤ mu x)
    (u v : X→ℝ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hu : ∀ x,0≤u x) (hv : ∀ x,0≤v x)
    (hmax : ∀ x,u x≤A) (hrms : weightedRMS mu v≤B) :
    weightedRMS mu (fun x=>u x*v x)≤A*B := by
  have hh := weightedRMS_sq_mono mu hm (fun x=>u x*v x)
    (fun x=>A*v x) (fun x=>by
      simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hu x) (hv x)),
        abs_of_nonneg (mul_nonneg hA (hv x))]
      exact mul_le_mul_of_nonneg_right (hmax x) (hv x))
  change _≤weightedRMS mu (fun x=>A • v x) at hh
  rw [weightedRMS_const_smul,abs_of_nonneg hA] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hrms hA)

end OperatorBudget

end

end LTIntRelease.LTInt.P05

