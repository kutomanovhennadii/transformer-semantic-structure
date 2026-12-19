/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures.
Auxiliary declarations required by the selected proofs and their elaboration context. -/
import LTIntRelease.Chapter06.Core.LegacyTreeGridSelection

namespace LTIntRelease.LTInt.P05

open Finset Filter Topology

open scoped BigOperators

noncomputable section

-- Finite common text alphabet, independent of which tree is chosen.

theorem learned_common_mass_total (N : ℕ) (t : LearnedTree)
    (ht : learnedLeafCount t=N) (m : ℕ) (hm : 0< m) (rho : ℝ) :
    ∑ x,learnedCommonTextMass N t ht m rho x=1 := by
  subst N
  simpa [learnedCommonTextMass] using learned_text_mass_total t m hm rho

theorem learned_common_mass_positive (N : ℕ) (t : LearnedTree)
    (ht : learnedLeafCount t=N) (m : ℕ) (hm : 0< m)
    (rho : ℝ) (hr : |rho|<1) (x : Fin N→LearnedToken m) :
    0<learnedCommonTextMass N t ht m rho x :=
  learned_text_full_support t m hm rho hr _

theorem learned_world_mass_continuous (t : LearnedTree) (m : ℕ)
    (w : LearnedWorld t m) :
    Continuous (fun rho=>learnedWorldMass t m rho w) := by
  unfold learnedWorldMass treeRootEdgeMass treeEdgeProduct treeEdgeMass
  fun_prop

theorem learned_text_mass_continuous (t : LearnedTree) (m : ℕ) (x : LearnedText t m) :
    Continuous (fun rho=>learnedTextMass t m rho x) := by
  classical
  unfold learnedTextMass
  apply continuous_finset_sum
  intro w hw
  by_cases h : learnedEmit t m w=x
  · simpa [h] using learned_world_mass_continuous t m w
  · simpa [h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

theorem learned_common_mass_continuous (N : ℕ) (t : LearnedTree)
    (ht : learnedLeafCount t=N) (m : ℕ) (x : Fin N→LearnedToken m) :
    Continuous (fun rho=>learnedCommonTextMass N t ht m rho x) :=
  learned_text_mass_continuous t m _

section KL

variable {X : Type*} [Fintype X]

def treeExactNLL (q : X→ℝ) (x : X) := -Real.log (q x)

def treeTextKL (p q : X→ℝ) : ℝ :=
  ∑ x,p x*(Real.log (p x)-Real.log (q x))

def treeKLPenalty (p q : ℝ) : ℝ := p*(Real.log p-Real.log q)-p+q

theorem tree_kl_penalty_nonnegative (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    0≤treeKLPenalty p q := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have H := mul_le_mul_of_nonneg_left h hp.le
  have he : p*(q/p)=q := by field_simp
  unfold treeKLPenalty
  nlinarith only [H,he]

theorem tree_kl_penalty_positive (p q : ℝ) (hp : 0<p) (hq : 0<q) (hne : p≠q) :
    0<treeKLPenalty p q := by
  have hne' : q/p≠1 := by
    intro h
    have he := (div_eq_iff hp.ne').mp h
    exact hne (by linarith)
  have h := Real.log_lt_sub_one_of_pos (div_pos hq hp) hne'
  rw [Real.log_div hq.ne' hp.ne'] at h
  have H := mul_lt_mul_of_pos_left h hp
  have he : p*(q/p)=q := by field_simp
  unfold treeKLPenalty
  nlinarith only [H,he]

theorem tree_kl_sum_penalty (p q : X→ℝ)
    (hp : ∑ x,p x=1) (hq : ∑ x,q x=1) :
    treeTextKL p q=∑ x,treeKLPenalty (p x) (q x) := by
  unfold treeTextKL treeKLPenalty
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,hp,hq]
  ring

theorem tree_kl_nonnegative (p q : X→ℝ)
    (hp : ∀ x,0<p x) (hq : ∀ x,0<q x) (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1) :
    0≤treeTextKL p q := by
  rw [tree_kl_sum_penalty p q hp1 hq1]
  exact Finset.sum_nonneg (fun x _=>tree_kl_penalty_nonnegative _ _ (hp x) (hq x))

theorem tree_kl_eq_zero_iff (p q : X→ℝ)
    (hp : ∀ x,0<p x) (hq : ∀ x,0<q x) (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1) :
    treeTextKL p q=0 ↔ p=q := by
  constructor
  · intro h
    funext x
    by_contra hne
    have h0 := tree_kl_penalty_positive (p x) (q x) (hp x) (hq x) hne
    have h1 := Finset.single_le_sum
      (f:=fun y=>treeKLPenalty (p y) (q y))
      (fun y _=>tree_kl_penalty_nonnegative _ _ (hp y) (hq y)) (mem_univ x)
    rw [←tree_kl_sum_penalty p q hp1 hq1,h] at h1
    linarith
  · rintro rfl
    simp [treeTextKL]

theorem tree_exact_risk_kl (p q : X→ℝ) :
    treeRisk p (treeExactNLL q)-treeRisk p (treeExactNLL p)=treeTextKL p q := by
  unfold treeRisk treeExactNLL treeTextKL
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem tree_exact_nll_continuous_on {A : Type*} [TopologicalSpace A]
    (p : A→X→ℝ) (s : Set A)
    (hc : ∀ x,ContinuousOn (fun a=>p a x) s) (hp : ∀ a∈s,∀ x,0<p a x)
    (x : X) : ContinuousOn (fun a=>treeExactNLL (p a) x) s := by
  intro a ha
  unfold treeExactNLL
  exact ((hc x a ha).log (hp a ha x).ne').neg

theorem tree_kl_continuous_on {A : Type*} [TopologicalSpace A]
    (p : X→ℝ) (q : A→X→ℝ) (s : Set A)
    (hc : ∀ x,ContinuousOn (fun a=>q a x) s) (hq : ∀ a∈s,∀ x,0<q a x) :
    ContinuousOn (fun a=>treeTextKL p (q a)) s := by
  unfold treeTextKL
  apply continuousOn_finset_sum
  intro x hx
  apply continuousOn_const.mul
  apply continuousOn_const.sub
  intro a ha
  exact (hc x a ha).log (hq a ha x).ne'

end KL

end

end LTIntRelease.LTInt.P05

