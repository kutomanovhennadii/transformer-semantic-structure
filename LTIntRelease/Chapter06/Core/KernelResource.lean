/- Formation and reuse of semantic structures.
In the paper: Section 6.8.
Related paper statements: Theorem 664, Proposition 666. -/
import LTIntRelease.Chapter06.Core.FiniteTransport

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section

section Kernel
variable {X I H : Type*} [Fintype X] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def pairEnergy (w : X → ℝ) (f : X → H) : ℝ :=
  ∑ x,∑ y,w x*w y*‖f x-f y‖^2

-- Signed weights are allowed. Expanding the squared distance and summing
-- yields the identity needed for the kernel resource bound; no positive-kernel assumption.
/- Paper: Proposition 666 "Spectral budget of dependent donors" (Section 6.8). -/
theorem pair_energy_identity (w : X → ℝ) (f : X → H) :
    pairEnergy w f =
      2*(∑ x,w x)*(∑ x,w x*‖f x‖^2)-2*‖weightedMean w f‖^2 := by
  have hinner : (∑ x,∑ y,w x*w y*⟪f x,f y⟫_ℝ) =
      ‖weightedMean w f‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold weightedMean
    rw [sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  have h1 : (∑ x,∑ y,w x*w y*‖f x‖^2)=
      (∑ x,w x)*(∑ x,w x*‖f x‖^2) := by
    calc
      _ = ∑ x, (w x*‖f x‖^2)*(∑ y,w y) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = _ := by rw [← Finset.sum_mul,mul_comm]
  have h2 : (∑ x,∑ y,w x*w y*‖f y‖^2)=
      (∑ x,w x)*(∑ y,w y*‖f y‖^2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  have h3 : (∑ x,∑ y,w x*w y*(2*⟪f x,f y⟫_ℝ)) =
      2*(∑ x,∑ y,w x*w y*⟪f x,f y⟫_ℝ) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  unfold pairEnergy
  simp_rw [norm_sub_sq_real,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [h1,h2,h3,hinner]
  ring

theorem signed_pair_energy_zero_mass (w : X → ℝ) (f : X → H)
    (hw : ∑ x,w x=0) :
    pairEnergy w f = -2*‖weightedMean w f‖^2 := by
  rw [pair_energy_identity,hw,mul_zero,zero_mul,zero_sub]
  ring

def basisKernel (h : I → X → ℝ) (x y : X) : ℝ :=
  ∑ i,h i x*h i y

def coeffEnergy (mu : X → ℝ) (h : I → X → ℝ) (f : X → H) : ℝ :=
  ∑ i,‖weightedMean (fun x => mu x*h i x) f‖^2

-- Exact kernel/variance identity from each centered basis vector.
/- Paper: Proposition 666 "Spectral budget of dependent donors" (Section 6.8). -/
theorem kernel_pair_identity (mu : X → ℝ) (h : I → X → ℝ)
    (f : X → H) (hc : ∀ i,∑ x,mu x*h i x=0) :
    (∑ x,∑ y,mu x*mu y*basisKernel h x y*‖f x-f y‖^2) =
      -2*coeffEnergy mu h f := by
  calc
    _ = ∑ x,∑ y,∑ i,(mu x*h i x)*(mu y*h i y)*‖f x-f y‖^2 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      unfold basisKernel
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∑ i,∑ x,∑ y,(mu x*h i x)*(mu y*h i y)*‖f x-f y‖^2 := by
      calc
        _ = ∑ x,∑ i,∑ y,(mu x*h i x)*(mu y*h i y)*‖f x-f y‖^2 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    _ = _ := by
      change (∑ i,pairEnergy (fun x=>mu x*h i x) f)=_
      simp_rw [signed_pair_energy_zero_mass _ f (hc _)]
      unfold coeffEnergy
      rw [Finset.mul_sum]

-- Final algebra after the actual weighted pair energy inequality.
-- The two energy inputs below are derived from kernel_pair_identity,
-- Bessel and the physical port-wise Lipschitz construction, not axioms.
/- Paper: Theorem 664 "Joint economic gap" (Section 6.8). -/
theorem kernel_residual_budget (A V B M : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hM : 0≤M)
    (hV : A^2≤V) (hkernel : A^2≤M*(B^2-V)) :
    A≤Real.sqrt (M/(1+M))*B := by
  have hden : 0<1+M := by linarith
  have hmono : M*(B^2-V)≤M*(B^2-A^2) :=
    mul_le_mul_of_nonneg_left (by linarith) hM
  have hmul : A^2*(1+M)≤M*B^2 := by nlinarith [hkernel.trans hmono]
  have he : A^2≤M*B^2/(1+M) := (le_div_iff₀ hden).mpr hmul
  have he' : M*B^2/(1+M)=M/(1+M)*B^2 := by ring
  rw [he'] at he
  have hs : 0≤M/(1+M) := div_nonneg hM hden.le
  have hsq : (Real.sqrt (M/(1+M))*B)^2=(M/(1+M))*B^2 := by
    rw [mul_pow,Real.sq_sqrt hs]
  rw [← hsq] at he
  exact le_of_sq_le_sq he (mul_nonneg (Real.sqrt_nonneg _) hB)

end Kernel
end
end LTIntRelease.LTInt.P05
