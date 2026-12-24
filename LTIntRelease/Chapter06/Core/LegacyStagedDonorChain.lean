/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 837. -/
import LTIntRelease.Chapter06.Core.LegacyStagedDonorLaw

namespace LTIntRelease.LTInt.P05

open Finset LTIntRelease.LTInt.P04

open scoped BigOperators

noncomputable section

section Refine

variable {H C D : Type*} [Fintype H] [Nonempty H]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def donorFullKL (w : H→ℝ) (p : H→C→ℝ) : ℝ :=
  ∑ h,∑ k,w h*w k*finiteKL (p h) (p k)

def factorFullKL (w : H→ℝ) (p : H→C→ℝ) : ℝ :=
  ∑ h,w h*finiteKL (p h) (mixLaw w p)

theorem staged_reader_KL_difference (g : C→D) (p q : C→ℝ)
    (hp : ∀ c,0<p c) (hq : ∀ c,0<q c)
    (hp1 : ∑ c,p c=1) (hq1 : ∑ c,q c=1)
    (hP : ∀ d,0<riskMarginal g p d) (hQ : ∀ d,0<riskMarginal g q d) :
    finiteKL p q=finiteKL (riskMarginal g p) (riskMarginal g q)+stagedReaderKL g p q := by
  exact finite_KL_partition_chain g p q hp hq hp1 hq1 hP hQ

theorem staged_donor_KL_difference (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (hp : ∀ h c,0<p h c) (hp1 : ∀ h,∑ c,p h c=1)
    (hP : ∀ h d,0<riskMarginal g (p h) d) :
    donorFullKL w p=donorFullKL w (fun h=>riskMarginal g (p h))+stagedDonorCost g w p := by
  unfold donorFullKL stagedDonorCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [staged_reader_KL_difference g (p h) (p k) (hp h) (hp k)
    (hp1 h) (hp1 k) (hP h) (hP k),mul_add]

theorem staged_information_KL_difference (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1)
    (hp : ∀ h c,0<p h c) (hp1 : ∀ h,∑ c,p h c=1)
    (hP : ∀ h d,0<riskMarginal g (p h) d) :
    factorFullKL w p=factorFullKL w (fun h=>riskMarginal g (p h))+stagedInformation g w p := by
  have hm : ∀ c,0< mixLaw w p c := mixLaw_pos w p hw hp
  have hm1 := mixLaw_normalized w p hw1 hp1
  have hM : ∀ d,0<riskMarginal g (mixLaw w p) d := by
    rw [staged_marginal_mixture]
    exact mixLaw_pos w (fun h=>riskMarginal g (p h)) hw hP
  unfold factorFullKL stagedInformation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [staged_reader_KL_difference g (p h) (mixLaw w p) (hp h) hm (hp1 h) hm1
    (hP h) hM,staged_marginal_mixture,mul_add]

theorem donor_full_KL_zero_constant (w : H→ℝ) (p : H→C→ℝ)
    (hp : ∀ h c,0<p h c) (hp1 : ∀ h,∑ c,p h c=1)
    (he : ∀ h k,p h=p k) : donorFullKL w p=0 := by
  unfold donorFullKL
  have hz (h k : H) : finiteKL (p h) (p k)=0 := by
    rw [he h k,finiteKL_eq_log _ _ (hp k) rfl]
    simp
  simp_rw [hz,mul_zero,Finset.sum_const_zero]

theorem factor_full_KL_zero_constant (w : H→ℝ) (p : H→C→ℝ)
    (hw1 : ∑ h,w h=1) (hp : ∀ h c,0<p h c)
    (he : ∀ h k,p h=p k) : factorFullKL w p=0 := by
  have hm (h : H) : mixLaw w p=p h := by
    funext c
    unfold mixLaw
    have h' (k : H) : p k c=p h c := congrFun (he k h) c
    simp_rw [h',← Finset.sum_mul,hw1,one_mul]
  unfold factorFullKL
  have hz (h : H) : finiteKL (p h) (mixLaw w p)=0 := by
    rw [hm h,finiteKL_eq_log _ _ (hp h) rfl]
    simp
  simp_rw [hz,mul_zero,Finset.sum_const_zero]

end Refine

theorem finite_refinement_telescope (A s : ℕ→ℝ)
    (h : ∀ j,A (j+1)=A j+s j) (k : ℕ) :
    A k=A 0+∑ j∈range k,s j := by
  induction k with
  | zero=>simp
  | succ k ih=>rw [h k,ih,Finset.sum_range_succ]; ring

section FullChain

variable {H : Type*} [Fintype H] [Nonempty H]

variable (C : ℕ→Type*) [∀ j,Fintype (C j)] [∀ j,DecidableEq (C j)]

variable (g : ∀ j,C (j+1)→C j) (w : H→ℝ) (p : ∀ j,H→C j→ℝ)

-- Independently declared refinements, including arbitrary joint refinements.
-- The law at a previous stage is the actual marginal of the next law.

theorem staged_full_chain (k : ℕ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1)
    (hp : ∀ j h c,0<p j h c) (hp1 : ∀ j h,∑ c,p j h c=1)
    (hprev : ∀ j h,riskMarginal (g j) (p (j+1) h)=p j h)
    (h0 : ∀ h k,p 0 h=p 0 k) :
    donorFullKL w (p k)=∑ j∈range k,stagedDonorCost (g j) w (p (j+1)) ∧
    factorFullKL w (p k)=∑ j∈range k,stagedInformation (g j) w (p (j+1)) := by
  have hP (j : ℕ) (h : H) (c : C j) :
      0<riskMarginal (g j) (p (j+1) h) c := by rw [hprev]; exact hp j h c
  have hD (j : ℕ) : donorFullKL w (p (j+1))=
      donorFullKL w (p j)+stagedDonorCost (g j) w (p (j+1)) := by
    rw [staged_donor_KL_difference (g j) w (p (j+1)) (hp _) (hp1 _) (hP j)]
    simp_rw [hprev]
  have hI (j : ℕ) : factorFullKL w (p (j+1))=
      factorFullKL w (p j)+stagedInformation (g j) w (p (j+1)) := by
    rw [staged_information_KL_difference (g j) w (p (j+1)) hw hw1
      (hp _) (hp1 _) (hP j)]
    simp_rw [hprev]
  have hd := finite_refinement_telescope
    (fun j=>donorFullKL w (p j)) (fun j=>stagedDonorCost (g j) w (p (j+1))) hD k
  have hi := finite_refinement_telescope
    (fun j=>factorFullKL w (p j)) (fun j=>stagedInformation (g j) w (p (j+1))) hI k
  rw [donor_full_KL_zero_constant w (p 0) (hp 0) (hp1 0) h0,zero_add] at hd
  rw [factor_full_KL_zero_constant w (p 0) hw1 (hp 0) h0,zero_add] at hi
  exact ⟨hd,hi⟩

-- Terminal law may be the actual full continuation Y itself, or its
-- bijective re-encoding. No artificial truncation of the target.

end FullChain

section ContextAverage

variable {B : Type*} [Fintype B]

variable (H : B→Type*) (C : B→ℕ→Type*)
  [∀ b,Fintype (H b)] [∀ b,Nonempty (H b)]
  [∀ b j,Fintype (C b j)] [∀ b j,DecidableEq (C b j)]

variable (mu : B→ℝ) (w : ∀ b,H b→ℝ)

variable (g : ∀ b j,C b (j+1)→C b j) (p : ∀ b j,H b→C b j→ℝ)

def contextualStageCost (j : ℕ) : ℝ :=
  ∑ b,mu b*stagedDonorCost (g b j) (w b) (p b (j+1))

def contextualStageInfo (j : ℕ) : ℝ :=
  ∑ b,mu b*stagedInformation (g b j) (w b) (p b (j+1))

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem contextual_full_refinement_chain (k : ℕ)
    (hw : ∀ b h,0<w b h) (hw1 : ∀ b,∑ h,w b h=1)
    (hp : ∀ b j h c,0<p b j h c) (hp1 : ∀ b j h,∑ c,p b j h c=1)
    (hprev : ∀ b j h,riskMarginal (g b j) (p b (j+1) h)=p b j h)
    (h0 : ∀ b h k,p b 0 h=p b 0 k) :
    (∑ b,mu b*donorFullKL (w b) (p b k))=
      ∑ j∈range k,contextualStageCost H C mu w g p j ∧
    (∑ b,mu b*factorFullKL (w b) (p b k))=
      ∑ j∈range k,contextualStageInfo H C mu w g p j := by
  constructor
  · unfold contextualStageCost
    simp_rw [(staged_full_chain (C _) (g _) (w _) (p _) k
      (hw _) (hw1 _) (hp _) (hp1 _) (hprev _) (h0 _)).1,Finset.mul_sum]
    exact Finset.sum_comm
  · unfold contextualStageInfo
    simp_rw [(staged_full_chain (C _) (g _) (w _) (p _) k
      (hw _) (hw1 _) (hp _) (hp1 _) (hprev _) (h0 _)).2,Finset.mul_sum]
    exact Finset.sum_comm

-- Conditional mutual information in the source is the difference of
-- true optimum entropies, not the error of a distinct learned reader.

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem contextual_factor_information_entropy (k : ℕ)
    (hw : ∀ b h,0<w b h) (hw1 : ∀ b,∑ h,w b h=1)
    (hp : ∀ b h c,0<p b k h c) (hp1 : ∀ b h,∑ c,p b k h c=1) :
    (∑ b,mu b*(P04.entropy (mixLaw (w b) (p b k))-
      ∑ h : H b,w b h * P04.entropy (W := C b k) (p b k h)))=∑ b,mu b*factorFullKL (w b) (p b k) := by
  apply Finset.sum_congr rfl
  intro b _
  rw [lower_factor_risk_gap (w b) (p b k) (hw b) (hw1 b) (hp b) (hp1 b)]
  rfl

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem contextual_positive_natural_pair (j : ℕ)
    (actual : ∀ b,H b→H b→C b (j+1)→ℝ)
    (hactual : ∀ b h k,actual b h k=p b (j+1) k)
    (hmu : ∀ b,0< mu b) (hw : ∀ b h,0<w b h)
    (hw1 : ∀ b,∑ h,w b h=1)
    (hp : ∀ b l h c,0<p b l h c)
    (hprev : ∀ b l h,riskMarginal (g b l) (p b (l+1) h)=p b l h)
    (hI : 0<contextualStageInfo H C mu w g p j) :
    ∃ b h k c,mu b*w b h*w b k*p b (j+1) h c>0 ∧
      stagedLaw (g b j) (actual b h h) c≠stagedLaw (g b j) (actual b h k) c := by
  have hb : ∃ b,0<stagedInformation (g b j) (w b) (p b (j+1)) := by
    by_contra h
    push_neg at h
    have hz : contextualStageInfo H C mu w g p j≤0 := by
      unfold contextualStageInfo
      exact Finset.sum_nonpos (fun b _=>mul_nonpos_of_nonneg_of_nonpos (hmu b).le (h b))
    linarith
  obtain ⟨b,hb⟩ := hb
  have hP (h : H b) (c : C b j) : 0<riskMarginal (g b j) (p b (j+1) h) c := by
    rw [hprev]; exact hp b j h c
  have hm : ∀ c,0<riskMarginal (g b j) (mixLaw (w b) (p b (j+1))) c := by
    rw [staged_marginal_mixture]
    exact mixLaw_pos _ _ (hw b) hP
  obtain ⟨h,k,c,hpos,hchange⟩ := staged_natural_pair_change (g b j) (w b) (p b (j+1))
    (actual b) (hactual b) (hw b) (hw1 b) (hp b (j+1)) hP hm hb
  exact ⟨b,h,k,c,by simpa only [mul_assoc] using mul_pos (hmu b) hpos,hchange⟩

end ContextAverage

end

end LTIntRelease.LTInt.P05

