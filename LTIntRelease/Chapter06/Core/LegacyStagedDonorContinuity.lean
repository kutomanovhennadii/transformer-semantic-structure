/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 837. -/
import LTIntRelease.Chapter06.Core.LegacyStagedDonorChain

namespace LTIntRelease.LTInt.P05

open Finset Set LTIntRelease.LTInt.P04

open scoped BigOperators Topology

noncomputable section

section ActualMarginals

variable {Y C D : Type*} [Fintype Y] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D]

theorem risk_marginal_positive_surj (f : Y→C) (p : Y→ℝ)
    (hp : ∀ y,0<p y) (hf : Function.Surjective f) (c : C) :
    0<riskMarginal f p c := by
  classical
  obtain ⟨y,hy⟩ := hf c
  unfold riskMarginal
  exact Finset.sum_pos (fun z _=>hp z) ⟨y,by simp [hy]⟩

theorem risk_marginal_composition (f : Y→C) (g : C→D) (p : Y→ℝ) :
    riskMarginal g (riskMarginal f p)=riskMarginal (g∘f) p := by
  classical
  funext d
  unfold riskMarginal
  simp only [Finset.sum_filter]
  calc
    _=∑ c:C,∑ y:Y,if g c=d then (if f y=c then p y else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      split <;> simp_all
    _=∑ y:Y,∑ c:C,if g c=d then (if f y=c then p y else 0) else 0 :=
      Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro y _
      have h (c : C) :
          (if g c=d then (if f y=c then p y else 0) else 0)=
            (if c=f y then (if g (f y)=d then p y else 0) else 0) := by
        by_cases hc : c=f y
        · subst c; simp
        · simp [hc,Ne.symm hc]
      simp_rw [h]
      simp [Function.comp_def]

end ActualMarginals

section ActualRefinements

variable {Y H : Type*} [Fintype Y] [Fintype H] [Nonempty H]

variable (C : ℕ→Type*) [∀ j,Fintype (C j)] [∀ j,DecidableEq (C j)]

variable (f : ∀ j,Y→C j) (g : ∀ j,C (j+1)→C j)

variable (w : H→ℝ) (p : H→Y→ℝ)

def actualRefinedLaw (j : ℕ) (h : H) : C j→ℝ :=
  riskMarginal (f j) (p h)

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem actual_refined_chain_law (k : ℕ)
    (hw : ∀ h,0<w h) (hw1 : ∑ h,w h=1)
    (hp : ∀ h y,0<p h y) (hp1 : ∀ h,∑ y,p h y=1)
    (hsurj : ∀ j,Function.Surjective (f j))
    (hprev : ∀ j,f j=g j∘f (j+1))
    (h0 : ∀ y z,f 0 y=f 0 z)
    (he : Function.Bijective (f k)) :
    donorFullKL w p=
      ∑ j∈range k,stagedDonorCost (g j) w (actualRefinedLaw C f p (j+1)) ∧
    factorFullKL w p=
      ∑ j∈range k,stagedInformation (g j) w (actualRefinedLaw C f p (j+1)) := by
  let P := actualRefinedLaw C f p
  have hP (j : ℕ) (h : H) (c : C j) : 0<P j h c :=
    risk_marginal_positive_surj _ _ (hp h) (hsurj j) c
  have hP1 (j : ℕ) (h : H) : ∑ c,P j h c=1 :=
    (risk_marginal_mass _ _).trans (hp1 h)
  have hlink (j : ℕ) (h : H) : riskMarginal (g j) (P (j+1) h)=P j h := by
    unfold P actualRefinedLaw
    rw [risk_marginal_composition,← hprev]
  have hstart (h l : H) : P 0 h=P 0 l := by
    funext c
    obtain ⟨y,hy⟩ := hsurj 0 c
    have hall : (Finset.univ.filter (fun z:Y=>f 0 z=c))=Finset.univ := by
      ext z
      simp [h0 z y,hy]
    unfold P actualRefinedLaw riskMarginal
    rw [hall,hp1 h,hp1 l]
  have H' := staged_full_chain C g w P k hw hw1 hP hP1 hlink hstart
  let e := Equiv.ofBijective (f k) he
  have hterm (h : H) (c : C k) : P k h c=p h (e.symm c) := by
    have hsingle : univ.filter (fun y:Y=>f k y=c)={e.symm c} := by
      classical
      ext y
      simp only [mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact e.apply_eq_iff_eq_symm_apply
    unfold P actualRefinedLaw riskMarginal
    rw [hsingle,Finset.sum_singleton]
  have hd : donorFullKL w (P k)=donorFullKL w p := by
    unfold donorFullKL
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    have hp' (a : H) : P k a=(fun c=>p a (e.symm c)) := funext (hterm a)
    rw [hp' h,hp' l]
    unfold finiteKL
    exact Fintype.sum_equiv e.symm _ _ (fun _=>rfl)
  have hi : factorFullKL w (P k)=factorFullKL w p := by
    unfold factorFullKL
    apply Finset.sum_congr rfl
    intro h _
    congr 1
    have hp' : P k h=(fun c=>p h (e.symm c)) := funext (hterm h)
    have hm : mixLaw w (P k)=(fun c=>mixLaw w p (e.symm c)) := by
      funext c
      unfold mixLaw
      apply Finset.sum_congr rfl
      intro l _
      rw [hterm]
    rw [hp',hm]
    unfold finiteKL
    exact Fintype.sum_equiv e.symm _ _ (fun _=>rfl)
  rw [hd] at H'
  rw [hi] at H'
  exact H'

end ActualRefinements

section Continuity

variable {X H C D : Type*} [TopologicalSpace X]
  [Fintype H] [Fintype C] [Fintype D] [DecidableEq D]

def observedStageCost (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (q : H→H→C→ℝ) : ℝ :=
  ∑ h,∑ k,w h*w k*(
    ∑ c,p h c*(Real.log (stagedLaw g (q h h) c)-
      Real.log (stagedLaw g (q h k) c)))

theorem observed_stage_exact (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (q : H→H→C→ℝ) (he : ∀ h k,q h k=p k) :
    observedStageCost g w p q=stagedDonorCost g w p := by
  unfold observedStageCost stagedDonorCost stagedReaderKL
  simp_rw [he]

theorem continuousAt_staged_law (g : C→D) (q : X→C→ℝ) (x : X)
    (hc : ∀ c,ContinuousAt (fun z=>q z c) x)
    (hm : ∀ d,0<riskMarginal g (q x) d) (c : C) :
    ContinuousAt (fun z=>stagedLaw g (q z) c) x := by
  have hsum (d : D) : ContinuousAt (fun z=>riskMarginal g (q z) d) x := by
    unfold riskMarginal
    exact tendsto_finset_sum _ (fun a _=>hc a)
  unfold stagedLaw
  exact (hc c).div (hsum (g c)) (hm (g c)).ne'

theorem continuousAt_observed_stage_cost (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (q : X→H→H→C→ℝ) (x : X)
    (hc : ∀ h k c,ContinuousAt (fun z=>q z h k c) x)
    (hp : ∀ h k c,0<q x h k c)
    (hm : ∀ h k d,0<riskMarginal g (q x h k) d) :
    ContinuousAt (fun z=>observedStageCost g w p (q z)) x := by
  have hlog (h k : H) (c : C) :
      ContinuousAt (fun z=>Real.log (stagedLaw g (q z h k) c)) x := by
    apply (continuousAt_staged_law g (fun z=>q z h k) x (hc h k) (hm h k) c).log
    exact (div_pos (hp h k c) (hm h k (g c))).ne'
  unfold observedStageCost
  apply tendsto_finset_sum
  intro h _
  apply tendsto_finset_sum
  intro k _
  apply continuousAt_const.mul
  apply tendsto_finset_sum
  intro c _
  exact continuousAt_const.mul ((hlog h h c).sub (hlog h k c))

-- Natural q and the intervened q are two outputs of the same actual
-- reader on matched complete states. No separately fitted donor head.

/- Paper: Proposition 837 "Cost of substitution in logarithmic risk" (Appendix G.4). -/
theorem observed_stage_positive_stable (g : C→D) (w : H→ℝ) (p : H→C→ℝ)
    (q : X→H→H→C→ℝ) (x : X)
    (hc : ∀ h k c,ContinuousAt (fun z=>q z h k c) x)
    (he : ∀ h k,q x h k=p k)
    (hp : ∀ h c,0<p h c)
    (hm : ∀ h d,0<riskMarginal g (p h) d)
    (hA : 0<stagedDonorCost g w p) :
    ∀ᶠ z in 𝓝 x,0<observedStageCost g w p (q z) := by
  have hcont := continuousAt_observed_stage_cost g w p q x hc
    (fun h k c=>by rw [he]; exact hp k c) (fun h k d=>by rw [he]; exact hm k d)
  have hpos : 0<observedStageCost g w p (q x) := by
    rw [observed_stage_exact g w p (q x) he]
    exact hA
  exact hcont.eventually (lt_mem_nhds hpos)

end Continuity

end

end LTIntRelease.LTInt.P05

