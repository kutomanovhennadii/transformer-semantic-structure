/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 837. -/
import LTIntRelease.Chapter06.Core.LegacyAnchoredRiskCertificates

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P04

open scoped BigOperators

noncomputable section

section Stage

variable {H C D : Type*} [Fintype H] [Nonempty H]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

-- At a fixed reached B, C is the finer observation and g C the
-- previous observation. Restrict to their actual positive supports.

def stagedLaw (g : C→D) (p : C→ℝ) (c : C) : ℝ :=
  p c/riskMarginal g p (g c)

def stagedReaderKL (g : C→D) (p q : C→ℝ) : ℝ :=
  ∑ c,p c*(Real.log (stagedLaw g p c)-Real.log (stagedLaw g q c))

def stagedDonorCost (g : C→D) (w : H→ℝ) (p : H→C→ℝ) : ℝ :=
  ∑ h,∑ k,w h*w k*stagedReaderKL g (p h) (p k)

def stagedInformation (g : C→D) (w : H→ℝ) (p : H→C→ℝ) : ℝ :=
  ∑ h,w h*stagedReaderKL g (p h) (mixLaw w p)

def stagedDonorResidual (g : C→D) (w : H→ℝ) (p : H→C→ℝ) : ℝ :=
  ∑ k,w k*stagedReaderKL g (mixLaw w p) (p k)

theorem staged_marginal_mixture (g : C→D) (w : H→ℝ) (p : H→C→ℝ) :
    riskMarginal g (mixLaw w p)=mixLaw w (fun h=>riskMarginal g (p h)) := by
  classical
  funext d
  unfold riskMarginal mixLaw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]

theorem staged_reader_KL_insert (g : C→D) (p q r : C→ℝ) :
    stagedReaderKL g p r=stagedReaderKL g p q+
      ∑ c,p c*(Real.log (stagedLaw g q c)-Real.log (stagedLaw g r c)) := by
  unfold stagedReaderKL
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

-- Exact conditional loss decomposition at fixed B, in expanded conditional KL notation.
-- The weight w k is NOT updated when the previous observation is known.

theorem staged_donor_decomposition (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (hw1 : ∑ h,w h=1) :
    stagedDonorCost g w p=stagedInformation g w p+stagedDonorResidual g w p := by
  let m := mixLaw w p
  have he (h k : H) := staged_reader_KL_insert g (p h) m (p k)
  have hfirst :
      (∑ h,∑ k,w h*w k*stagedReaderKL g (p h) m)=
      ∑ h,w h*stagedReaderKL g (p h) m := by
    apply Finset.sum_congr rfl
    intro h _
    calc
      _=∑ k,w k*(w h*stagedReaderKL g (p h) m) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _=_ := by rw [← Finset.sum_mul,hw1,one_mul]
  have hsecond :
      (∑ h,∑ k,w h*w k*
        ∑ c,p h c*(Real.log (stagedLaw g m c)-Real.log (stagedLaw g (p k) c)))=
      ∑ k,w k*stagedReaderKL g m (p k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    unfold stagedReaderKL
    simp only [Finset.mul_sum]
    calc
      _=∑ h,∑ c,(w h*p h c)*
        (w k*(Real.log (stagedLaw g m c)-Real.log (stagedLaw g (p k) c))) := by
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _=∑ c,∑ h,(w h*p h c)*
        (w k*(Real.log (stagedLaw g m c)-Real.log (stagedLaw g (p k) c))) :=
        Finset.sum_comm
      _=_ := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← Finset.sum_mul]
        change m c*(w k*(_-_))=_
        ring
  unfold stagedDonorCost stagedInformation stagedDonorResidual
  change (∑ h,∑ k,w h*w k*stagedReaderKL g (p h) (p k))=_
  simp_rw [he,mul_add,Finset.sum_add_distrib]
  exact congrArg₂ (·+·) hfirst hsecond

-- The actual conditional probability on one reached fiber.

abbrev StageFiber (g : C→D) (d : D) := {c : C // g c=d}

def stagedFiberLaw (g : C→D) (p : C→ℝ) (d : D)
    (c : StageFiber g d) : ℝ :=
  p c.val/riskMarginal g p d

theorem staged_fiber_normalized (g : C→D) (p : C→ℝ) (d : D)
    (hd : 0<riskMarginal g p d) :
    ∑ c:StageFiber g d,stagedFiberLaw g p d c=1 := by
  classical
  unfold stagedFiberLaw
  rw [← Finset.sum_div]
  have he : (∑ c:StageFiber g d,p c.val)=riskMarginal g p d := by
    unfold riskMarginal
    exact (Finset.sum_subtype (univ.filter (fun c=>g c=d))
      (fun c=>by simp) p).symm
  rw [he,div_self hd.ne']

theorem staged_fiber_positive (g : C→D) (p : C→ℝ) (d : D)
    (hp : ∀ c,0<p c) (hd : 0<riskMarginal g p d)
    (c : StageFiber g d) : 0<stagedFiberLaw g p d c :=
  div_pos (hp c.val) hd

theorem staged_fiber_sum (g : C→D) (f : C→ℝ) :
    (∑ d:D,∑ c:StageFiber g d,f c.val)=∑ c,f c := by
  classical
  have he (d : D) : (∑ c:StageFiber g d,f c.val)=riskMarginal g f d := by
    unfold riskMarginal
    exact (Finset.sum_subtype (univ.filter (fun c=>g c=d))
      (fun c=>by simp) f).symm
  simp_rw [he]
  exact risk_marginal_mass g f

-- This is the actual expectation over the old-context law, with
-- normalized conditional KL on each fiber, not an arbitrary score.

theorem staged_reader_KL_conditional (g : C→D) (p q : C→ℝ)
    (hp : ∀ c,0<p c) (hq : ∀ c,0<q c)
    (hP : ∀ d,0<riskMarginal g p d) (hQ : ∀ d,0<riskMarginal g q d) :
    stagedReaderKL g p q=
      ∑ d,riskMarginal g p d*
        finiteKL (stagedFiberLaw g p d) (stagedFiberLaw g q d) := by
  classical
  unfold stagedReaderKL
  rw [← staged_fiber_sum g (fun c=>p c*
    (Real.log (stagedLaw g p c)-Real.log (stagedLaw g q c)))]
  apply Finset.sum_congr rfl
  intro d _
  rw [finiteKL_eq_log _ _ (staged_fiber_positive g q d hq (hQ d))
    ((staged_fiber_normalized g p d (hP d)).trans
      (staged_fiber_normalized g q d (hQ d)).symm),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have he := c.property
  unfold stagedLaw stagedFiberLaw
  rw [he]
  have hm : riskMarginal g p d*(p c.val/riskMarginal g p d)=p c.val := by
    field_simp [(hP d).ne']
  rw [← mul_assoc,hm]

theorem staged_reader_KL_nonnegative (g : C→D) (p q : C→ℝ)
    (hp : ∀ c,0<p c) (hq : ∀ c,0<q c)
    (hP : ∀ d,0<riskMarginal g p d) (hQ : ∀ d,0<riskMarginal g q d) :
    0≤stagedReaderKL g p q := by
  rw [staged_reader_KL_conditional g p q hp hq hP hQ]
  exact Finset.sum_nonneg (fun d _=>mul_nonneg (hP d).le
    (finiteKL_nonneg_positive_reference _ _
      (fun c=>(staged_fiber_positive g p d hp (hP d) c).le)
      (staged_fiber_positive g q d hq (hQ d))))

-- Actual posterior of H after the preceding structural observation.

def stagedPosterior (g : C→D) (w : H→ℝ) (p : H→C→ℝ) (d : D) (h : H) : ℝ :=
  w h*riskMarginal g (p h) d/riskMarginal g (mixLaw w p) d

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem staged_information_actual_posterior (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (hw : ∀ h,0<w h) (hp : ∀ h c,0<p h c)
    (hP : ∀ h d,0<riskMarginal g (p h) d)
    (hm : ∀ d,0<riskMarginal g (mixLaw w p) d) :
    stagedInformation g w p=
      ∑ d,riskMarginal g (mixLaw w p) d*
        ∑ h,stagedPosterior g w p d h*
          finiteKL (stagedFiberLaw g (p h) d) (stagedFiberLaw g (mixLaw w p) d) := by
  unfold stagedInformation
  simp_rw [staged_reader_KL_conditional g _ _ (hp _) (mixLaw_pos w p hw hp) (hP _) hm,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro h _
  unfold stagedPosterior
  field_simp [(hm d).ne']
  <;> ring

theorem staged_residual_actual_donor (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (hw : ∀ h,0<w h) (hp : ∀ h c,0<p h c)
    (hP : ∀ h d,0<riskMarginal g (p h) d)
    (hm : ∀ d,0<riskMarginal g (mixLaw w p) d) :
    stagedDonorResidual g w p=
      ∑ d,riskMarginal g (mixLaw w p) d*
        ∑ k,w k*finiteKL (stagedFiberLaw g (mixLaw w p) d)
          (stagedFiberLaw g (p k) d) := by
  unfold stagedDonorResidual
  simp_rw [staged_reader_KL_conditional g _ _ (mixLaw_pos w p hw hp) (hp _) hm (hP _),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  ring

-- Conditional KL formula, including the asymmetric conditioning.

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem staged_donor_actual_conditional (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1) (hp : ∀ h c,0<p h c)
    (hP : ∀ h d,0<riskMarginal g (p h) d)
    (hm : ∀ d,0<riskMarginal g (mixLaw w p) d) :
    stagedDonorCost g w p=
      (∑ d,riskMarginal g (mixLaw w p) d*
        ∑ h,stagedPosterior g w p d h*
          finiteKL (stagedFiberLaw g (p h) d) (stagedFiberLaw g (mixLaw w p) d))+
      (∑ d,riskMarginal g (mixLaw w p) d*
        ∑ k,w k*finiteKL (stagedFiberLaw g (mixLaw w p) d)
          (stagedFiberLaw g (p k) d)) := by
  rw [staged_donor_decomposition g w p hw1,
    staged_information_actual_posterior g w p hw hp hP hm,
    staged_residual_actual_donor g w p hw hp hP hm]

-- A positive structural information term forces an actual natural
-- pair with different conditional prediction under the SAME reader.
-- The matched group contract is explicit, not deduced from fit.

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem staged_natural_pair_change (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (actual : H→H→C→ℝ) (hactual : ∀ h k,actual h k=p k)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1) (hp : ∀ h c,0<p h c)
    (hP : ∀ h d,0<riskMarginal g (p h) d)
    (hm : ∀ d,0<riskMarginal g (mixLaw w p) d)
    (hI : 0<stagedInformation g w p) :
    ∃ h k c,w h*w k*p h c>0 ∧
      stagedLaw g (actual h h) c≠stagedLaw g (actual h k) c := by
  have hR : 0≤stagedDonorResidual g w p := by
    unfold stagedDonorResidual
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (hw k).le
      (staged_reader_KL_nonnegative g _ _ (mixLaw_pos w p hw hp) (hp k) hm (hP k)))
  have hA : 0<stagedDonorCost g w p := by
    rw [staged_donor_decomposition g w p hw1]
    linarith
  by_contra he
  push_neg at he
  have hz (h k : H) (c : C) : stagedLaw g (p h) c=stagedLaw g (p k) c := by
    have H := he h k c (mul_pos (mul_pos (hw h) (hw k)) (hp h c))
    simpa only [hactual] using H
  have hzero : stagedDonorCost g w p=0 := by
    unfold stagedDonorCost stagedReaderKL
    have hk (h k : H) : (∑ c,p h c*(Real.log (stagedLaw g (p h) c)-
        Real.log (stagedLaw g (p k) c)))=0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [hz h k c,sub_self,mul_zero]
    simp_rw [hk,mul_zero,Finset.sum_const_zero]
  linarith

end Stage

end

end LTIntRelease.LTInt.P05

