/- Shared formal support for the paper results.
In the paper: Section 1.4.
Related paper statements: Theorem 57. -/
import LTIntRelease.Support.LTabs.A04.Core
import LTIntRelease.Support.Propagation

namespace LTIntRelease.LTabs.A04
open scoped BigOperators Topology
open Filter
noncomputable section
variable {I : Type*} [DecidableEq I]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def rate (J : Finset I) (a h : I → ℝ) : I → ℝ :=
  fun j => a j * (h j - avg J a h)

theorem rate_mass (J : Finset I) (a h : I → ℝ) (ha : mass J a=1) :
    mass J (rate J a h)=0 := by
  unfold rate mass avg at *
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, smul_eq_mul]
  rw [ha, one_mul, sub_self]

/- Paper: Theorem 57 "Total differential of attention" (Section 1.4). -/
def rateCLM (J : Finset I) (a : I → ℝ) (du : I → E →L[ℝ] ℝ) (j : I) :
    E →L[ℝ] ℝ := a j • (du j - ∑ k ∈ J, a k • du k)

theorem rateCLM_apply (J : Finset I) (a : I → ℝ)
    (du : I → E →L[ℝ] ℝ) (j : I) (h : E) :
    rateCLM J a du j h=rate J a (fun k => du k h) j := by
  simp [rateCLM, rate, avg, ContinuousLinearMap.sum_apply, smul_eq_mul]

/- Paper: Theorem 57 "Total differential of attention" (Section 1.4). -/
/-- Full Fréchet derivative; u may be a function of all common parameters. -/
theorem soft_hasFDerivAt (J : Finset I) (hJ : J.Nonempty)
    (u : I → E → ℝ) (du : I → E →L[ℝ] ℝ) (x : E)
    (hu : ∀ k ∈ J, HasFDerivAt (u k) (du k) x)
    (j : I) (hj : j ∈ J) :
    HasFDerivAt (fun y => soft J (fun k => u k y) j)
      (rateCLM J (soft J (fun k => u k x)) du j) x := by
  let W := fun y : E => ∑ k ∈ J, Real.exp (u k y)
  let DW : E →L[ℝ] ℝ := ∑ k ∈ J, Real.exp (u k x) • du k
  have hw : HasFDerivAt W DW x := HasFDerivAt.sum (fun k hk => (hu k hk).exp)
  have hn : W x ≠ 0 := (mass_pos J hJ _ (fun k hk => Real.exp_pos _)).ne'
  have hinv : HasFDerivAt (fun y => (W y)⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(W x ^ 2)⁻¹)).comp DW) x :=
    (hasFDerivAt_inv hn).comp x hw
  have hd := (hu j hj).exp.mul hinv
  have hf : (fun y => soft J (fun k => u k y) j) = fun y => Real.exp (u j y) * (W y)⁻¹ := by
    funext y
    simp only [soft, weight, mass, W, div_eq_mul_inv]
  rw [hf]
  refine hd.congr_fderiv ?_
  have hn' : (∑ l ∈ J, Real.exp (u l x)) ≠ 0 := hn
  ext h
  simp only [rateCLM, soft, weight, mass, W, DW,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun k hk =>
    show Real.exp (u k x) / (∑ l ∈ J, Real.exp (u l x)) * du k h =
      (Real.exp (u k x) * du k h) / (∑ l ∈ J, Real.exp (u l x)) by ring),
    ← Finset.sum_div]
  field_simp [hn']
  ring

/- Paper: Theorem 57 "Total differential of attention" (Section 1.4). -/
def outputCLM (J : Finset I) (a : I → ℝ) (v : I → F)
    (du : I → E →L[ℝ] ℝ) (dv : I → E →L[ℝ] F) : E →L[ℝ] F :=
  ∑ j ∈ J, (a j • dv j + (rateCLM J a du j).smulRight (v j))

/- Paper: Theorem 57 "Total differential of attention" (Section 1.4). -/
theorem attend_hasFDerivAt (J : Finset I) (hJ : J.Nonempty)
    (u : I → E → ℝ) (v : I → E → F)
    (du : I → E →L[ℝ] ℝ) (dv : I → E →L[ℝ] F) (x : E)
    (hu : ∀ j ∈ J, HasFDerivAt (u j) (du j) x)
    (hv : ∀ j ∈ J, HasFDerivAt (v j) (dv j) x) :
    HasFDerivAt (fun y => attend J (fun j => u j y) (fun j => v j y))
      (outputCLM J (soft J (fun j => u j x)) (fun j => v j x) du dv) x := by
  unfold attend avg outputCLM
  exact HasFDerivAt.sum (fun j hj => (soft_hasFDerivAt J hJ u du x hu j hj).smul (hv j hj))

/- Paper: Theorem 57 "Total differential of attention" (Section 1.4). -/
theorem outputCLM_centered (J : Finset I) (a : I → ℝ)
    (v : I → F) (du : I → E →L[ℝ] ℝ) (dv : I → E →L[ℝ] F)
    (h : E) :
    outputCLM J a v du dv h =
      avg J a (fun j => dv j h) +
      avg J a (fun j => (du j h) • (v j-avg J a v)) := by
  unfold outputCLM
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    rateCLM_apply, Finset.sum_add_distrib]
  unfold rate avg
  simp only [sub_mul, mul_sub, sub_smul, mul_smul, smul_sub, Finset.sum_sub_distrib]
  -- Both subtracted double sums are scalar times the same vector.
  congr 1
  rw [show (∑ j ∈ J, a j • ((∑ k ∈ J, a k • du k h) • v j)) =
        (∑ k ∈ J, a k • du k h) • (∑ j ∈ J, a j • v j) by
          rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro j hj
          rw [smul_comm]]
  rw [Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => smul_assoc _ _ _)

/- Paper: Theorem 57 "Total differential of attention" (Section 1.4). -/
theorem kernel_hasFDerivAt (J : Finset I) (hJ : J.Nonempty)
    (w : I → E → ℝ) (v : I → E → F)
    (dw : I → E →L[ℝ] ℝ) (dv : I → E →L[ℝ] F) (x : E)
    (hp : ∀ j ∈ J, 0 < w j x)
    (hw : ∀ j ∈ J, HasFDerivAt (w j) (dw j) x)
    (hv : ∀ j ∈ J, HasFDerivAt (v j) (dv j) x) :
    HasFDerivAt (fun y => kernel J (fun j => w j y) (fun j => v j y))
      (outputCLM J (weight J (fun j => w j x)) (fun j => v j x)
        (fun j => (w j x)⁻¹ • dw j) dv) x := by
  let W := fun y : E => mass J (fun j => w j y)
  let DW : E →L[ℝ] ℝ := ∑ j ∈ J, dw j
  have hW : HasFDerivAt W DW x := HasFDerivAt.sum hw
  have hn : W x ≠ 0 := (mass_pos J hJ _ hp).ne'
  let a := weight J (fun j => w j x)
  let du := fun j => (w j x)⁻¹ • dw j
  have ha : ∀ j ∈ J, HasFDerivAt (fun y => weight J (fun k => w k y) j)
      (rateCLM J a du j) x := by
    intro j hj
    have hinv : HasFDerivAt (fun y => (W y)⁻¹)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(W x ^ 2)⁻¹)).comp DW) x :=
      (hasFDerivAt_inv hn).comp x hW
    have H := (hw j hj).mul hinv
    have hf : (fun y => weight J (fun k => w k y) j) = fun y => w j y * (W y)⁻¹ := by
      funext y
      simp only [weight, W, div_eq_mul_inv]
    rw [hf]
    refine H.congr_fderiv ?_
    have hn' : mass J (fun j => w j x) ≠ 0 := hn
    ext h
    simp only [rateCLM,a,du,weight,W,DW,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply]
    have hs : (∑ k ∈ J, w k x / mass J (fun j => w j x) * ((w k x)⁻¹ * dw k h)) =
        (∑ k ∈ J,dw k h)/mass J (fun j => w j x) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      field_simp [(hp k hk).ne',hn']
      ring
    rw [hs]
    field_simp [(hp j hj).ne',hn']
    ring
  unfold kernel avg outputCLM
  exact HasFDerivAt.sum (fun j hj => (ha j hj).smul (hv j hj))

end
end LTIntRelease.LTabs.A04
