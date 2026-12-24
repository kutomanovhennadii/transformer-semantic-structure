/- Formation and reuse of semantic structures.
In the paper: Sections 6.4, 7.2.
Related paper statements: Definition 602, Definition 686. -/
import LTIntRelease.Chapter06.Core.KernelResource
import LTIntRelease.Chapter06.Core.ResourceConsequences
import LTIntRelease.Chapter06.Core.ActualTransport

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section

section Bessel
variable {X I H : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def basisCoeff (mu : X→ℝ) (h : I→X→ℝ) (f : X→H) (i : I) : H :=
  weightedMean (fun x=>mu x*h i x) f

/- Paper: Definition 602 "Two differences" (Section 6.4);
   Definition 686 "Projection of a record" (Section 7.2). -/
def basisProject (mu : X→ℝ) (h : I→X→ℝ) (f : X→H) (x : X) : H :=
  ∑ i,h i x • basisCoeff mu h f i

-- Finite weighted Bessel for vector-valued response tables. This uses
-- the actual orthonormality identity, not a postulated projection bound.
theorem basis_energy_le_second_moment (mu : X→ℝ) (h : I→X→ℝ)
    (hmu : ∀ x,0≤ mu x)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (f : X→H) :
    coeffEnergy mu h f≤∑ x,mu x*‖f x‖^2 := by
  classical
  let a := basisCoeff mu h f
  let P := basisProject mu h f
  have hc : (∑ x,mu x*⟪f x,P x⟫_ℝ)=∑ i,‖a i‖^2 := by
    calc
      _ = ∑ x,∑ i,(mu x*h i x)*⟪f x,a i⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro x hx
        unfold P basisProject
        rw [inner_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [real_inner_smul_right]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← real_inner_self_eq_norm_sq]
        unfold a basisCoeff weightedMean
        rw [sum_inner]
        simp only [real_inner_smul_left]
  have hP : (∑ x,mu x*‖P x‖^2)=∑ i,‖a i‖^2 := by
    calc
      _ = ∑ x,∑ i,∑ j,(mu x*h i x*h j x)*⟪a i,a j⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro x hx
        unfold P basisProject
        rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
        simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ i,∑ j,(∑ x,mu x*h i x*h j x)*⟪a i,a j⟫_ℝ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_mul]
      _ = _ := by
        simp_rw [hortho]
        simp [ite_mul,real_inner_self_eq_norm_sq]
  have hnonneg : 0≤∑ x,mu x*‖f x-P x‖^2 :=
    Finset.sum_nonneg (fun x _=>mul_nonneg (hmu x) (sq_nonneg _))
  have he : (∑ x,mu x*‖f x-P x‖^2)=
      (∑ x,mu x*‖f x‖^2)+(∑ x,mu x*‖P x‖^2)-
      2*(∑ x,mu x*⟪f x,P x⟫_ℝ) := by
    simp_rw [norm_sub_sq_real,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have ht : (∑ x,mu x * (2*⟪f x,P x⟫_ℝ)) = 2*(∑ x,mu x*⟪f x,P x⟫_ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [ht]
    ring
  rw [he,hP,hc] at hnonneg
  change (∑ i,‖a i‖^2)≤_
  linarith

theorem basisCoeff_center (mu : X→ℝ) (h : I→X→ℝ)
    (hc : ∀ i,∑ x,mu x*h i x=0) (f : X→H) (i : I) :
    basisCoeff mu h (weightedCenter mu f) i=basisCoeff mu h f i := by
  unfold basisCoeff weightedMean weightedCenter
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hc i,zero_smul,sub_zero]

theorem basis_energy_le_variance (mu : X→ℝ) (h : I→X→ℝ)
    (hmu : ∀ x,0≤ mu x)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (f : X→H) :
    coeffEnergy mu h f≤∑ x,mu x*‖weightedCenter mu f x‖^2 := by
  have hb := basis_energy_le_second_moment mu h hmu hortho (weightedCenter mu f)
  have he : coeffEnergy mu h (weightedCenter mu f)=coeffEnergy mu h f := by
    unfold coeffEnergy
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun z : H=>‖z‖^2) (basisCoeff_center mu h hc f i)
  rw [he] at hb
  exact hb

end Bessel

section KernelSlack
variable {X I H K : Type*} [Fintype X] [DecidableEq X]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

-- Pair energy is twice the variance under a normalized law.
theorem pair_energy_variance (mu : X→ℝ) (hmu : ∀ x,0≤ mu x)
    (hmu1 : ∑ x,mu x=1) (f : X→H) :
    pairEnergy mu f=2*(∑ x,mu x*‖weightedCenter mu f x‖^2) := by
  have hv := weighted_variance_split mu hmu hmu1 f (0:H)
  simp only [sub_zero] at hv
  rw [weightedRMS_sq mu f hmu,weightedRMS_sq mu (weightedCenter mu f) hmu] at hv
  rw [pair_energy_identity, hmu1]
  linarith

-- The nonnegative slack is zero on the diagonal. The
-- signed kernel need NOT be nonnegative. It is only bounded above off
-- diagonal, exactly as in the proof in the paper.
theorem kernel_slack_physical_bound
    (mu : X→ℝ) (h : I→X→ℝ) (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (f : X→H) (D : X→K) (B M : ℝ) (hB : 0≤B) (hM : 0≤M)
    (hD0 : weightedMean mu D=0)
    (hD : ∑ x,mu x*‖D x‖^2=B^2)
    (hDorth : ∀ i,basisCoeff mu h D i=0)
    (hLip : ∀ x y,‖f x-f y‖≤‖D x-D y‖)
    (hK : ∀ x y,x≠y→basisKernel h x y≤M) :
    Real.sqrt (coeffEnergy mu h f)≤Real.sqrt (M/(1+M))*B := by
  let slack := fun x y=>‖D x-D y‖^2-‖f x-f y‖^2
  let V := ∑ x,mu x*‖weightedCenter mu f x‖^2
  let A := Real.sqrt (coeffEnergy mu h f)
  have hA0 : 0≤coeffEnergy mu h f := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hA : A^2=coeffEnergy mu h f := Real.sq_sqrt hA0
  have hslack : ∀ x y,0≤slack x y := by
    intro x y
    dsimp [slack]
    nlinarith [hLip x y,norm_nonneg (f x-f y),norm_nonneg (D x-D y)]
  have hdiag : ∀ x,slack x x=0 := by intro x; simp [slack]
  have hcoeffD : coeffEnergy mu h D=0 := by
    unfold coeffEnergy
    change (∑ i,‖basisCoeff mu h D i‖^2)=0
    simp [hDorth]
  have hkernel : (∑ x,∑ y,mu x*mu y*basisKernel h x y*slack x y)=
      2*coeffEnergy mu h f := by
    simp only [slack,mul_sub,Finset.sum_sub_distrib]
    rw [kernel_pair_identity mu h D hc,kernel_pair_identity mu h f hc,hcoeffD]
    ring
  have hpair : (∑ x,∑ y,mu x*mu y*slack x y)=2*(B^2-V) := by
    simp only [slack,mul_sub,Finset.sum_sub_distrib]
    change pairEnergy mu D-pairEnergy mu f=_
    rw [centered_pair_variance mu D hmu1 hD0,hD,pair_energy_variance mu hmu hmu1 f]
  have hineq : (∑ x,∑ y,mu x*mu y*basisKernel h x y*slack x y)≤
      M*(∑ x,∑ y,mu x*mu y*slack x y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y hy
    by_cases he : x=y
    · subst y
      rw [hdiag]
      simp
    · have hb := mul_le_mul_of_nonneg_right (hK x y he)
        (mul_nonneg (mul_nonneg (hmu x) (hmu y)) (hslack x y))
      calc
        _ = basisKernel h x y*(mu x*mu y*slack x y) := by ring
        _ ≤ M*(mu x*mu y*slack x y) := hb
  rw [hkernel,hpair] at hineq
  have hV : A^2≤V := by
    rw [hA]
    exact basis_energy_le_variance mu h hmu hc hortho f
  have hb : A^2≤M*(B^2-V) := by rw [hA]; linarith
  exact kernel_residual_budget A V B M (Real.sqrt_nonneg _) hB hM hV hb

end KernelSlack

section PortLift
variable {X I H : Type*} [Fintype X] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def residualPortPrice (mu : X→ℝ) (L : I→ℝ) (R : I→X→H) (i : I) : ℝ :=
  L i*weightedRMS mu (R i)

def totalResidualPrice (mu : X→ℝ) (L : I→ℝ) (R : I→X→H) : ℝ :=
  ∑ i,residualPortPrice mu L R i

-- Zero-priced ports cannot contribute to the Lipschitz variation
-- on the actual positive-weight residual support.
theorem zero_port_price_variation (mu : X→ℝ) (hmu : ∀ x,0< mu x)
    (L : I→ℝ) (R : I→X→H) (i : I)
    (hz : residualPortPrice mu L R i=0) (x y : X) :
    L i*‖R i x-R i y‖=0 := by
  rcases mul_eq_zero.mp hz with hL|hR
  · rw [hL,zero_mul]
  · have hx := point_mass_norm_bound mu (R i) hmu x
    have hy := point_mass_norm_bound mu (R i) hmu y
    rw [hR,zero_div] at hx hy
    have hzx : R i x=0 := norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
    have hzy : R i y=0 := norm_eq_zero.mp (le_antisymm hy (norm_nonneg _))
    simp [hzx,hzy]

def residualPortScale (mu : X→ℝ) (L : I→ℝ) (R : I→X→H) (i : I) : ℝ :=
  totalResidualPrice mu L R*(L i)^2/residualPortPrice mu L R i

def physicalResidualLift (mu : X→ℝ) (L : I→ℝ) (R : I→X→H) (x : X) :
    PiLp 2 (fun _ : I=>H) :=
  weightedL2 (residualPortScale mu L R) (fun i=>R i x)

theorem residualPortScale_nonneg (mu : X→ℝ) (L : I→ℝ) (R : I→X→H)
    (hL : ∀ i,0≤L i) (i : I) : 0≤residualPortScale mu L R i := by
  have hp : ∀ j,0≤residualPortPrice mu L R j :=
    fun j=>mul_nonneg (hL j) (weightedRMS_nonneg mu (R j))
  have hB : 0≤totalResidualPrice mu L R := Finset.sum_nonneg (fun j _=>hp j)
  exact div_nonneg (mul_nonneg hB (sq_nonneg _)) (hp i)

-- The physical rescaling has exactly the required RMS B, including
-- zero prices. It is the weighted Hilbert sum, not a maximum norm.
theorem physicalResidualLift_energy (mu : X→ℝ) (hmu : ∀ x,0≤ mu x)
    (L : I→ℝ) (hL : ∀ i,0≤L i) (R : I→X→H) :
    ∑ x,mu x*‖physicalResidualLift mu L R x‖^2=
      (totalResidualPrice mu L R)^2 := by
  let B := totalResidualPrice mu L R
  let b := residualPortPrice mu L R
  let w := residualPortScale mu L R
  have hw : ∀ i,0≤w i := residualPortScale_nonneg mu L R hL
  have hpoint : ∀ x,‖physicalResidualLift mu L R x‖^2=∑ i,w i*‖R i x‖^2 :=
    fun x=>weightedRMS_sq w (fun i=>R i x) hw
  simp_rw [hpoint,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i,w i*weightedRMS mu (R i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [weightedRMS_sq mu (R i) hmu,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ i,B*b i := by
      apply Finset.sum_congr rfl
      intro i hi
      change (B*(L i)^2/b i)*weightedRMS mu (R i)^2=B*b i
      by_cases hb : b i=0
      · simp [hb]
      · field_simp [hb]
        dsimp [b,residualPortPrice]
        ring
    _ = _ := by rw [← Finset.mul_sum]; change B*B=B^2; ring

theorem physicalResidualLift_center (mu : X→ℝ) (L : I→ℝ) (R : I→X→H)
    (hR : ∀ i,weightedMean mu (R i)=0) :
    weightedMean mu (physicalResidualLift mu L R)=0 := by
  let w := residualPortScale mu L R
  classical
  let T := weightedL2Map (H:=H) w
  change weightedMean mu (fun x=>T (fun i=>R i x))=0
  rw [weightedMean_linear]
  have he : weightedMean mu (fun x i=>R i x)=0 := by
    funext i
    rw [weightedMean_context_eval,hR i]
    rfl
  rw [he,map_zero]

theorem physicalResidualLift_basis_zero {J : Type*} [Fintype J]
    (mu : X→ℝ) (h : J→X→ℝ) (L : I→ℝ) (R : I→X→H)
    (hR : ∀ i j,basisCoeff mu h (R i) j=0) (j : J) :
    basisCoeff mu h (physicalResidualLift mu L R) j=0 := by
  let w := residualPortScale mu L R
  classical
  let T := weightedL2Map (H:=H) w
  change weightedMean (fun x=>mu x*h j x) (fun x=>T (fun i=>R i x))=0
  rw [weightedMean_linear]
  have he : weightedMean (fun x=>mu x*h j x) (fun x i=>R i x)=0 := by
    funext i
    rw [weightedMean_context_eval]
    exact hR i j
  rw [he,map_zero]

end PortLift
end
end LTIntRelease.LTInt.P05
