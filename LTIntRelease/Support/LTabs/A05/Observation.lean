/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A05.Core

namespace LTIntRelease.LTabs.A05
open scoped BigOperators
open Finset
open LTIntRelease.LTabs.A04
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {F Y : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]

def obsEq {X B : Type*} (U : Set X) (f g : X → B) : Prop :=
  ∀ x ∈ U,f x=g x

theorem obs_comp {X B D : Type*} (U : Set X) (f g : X → B) (h k : B → D)
    (he : obsEq U f g) (hd : ∀ x∈U,h (f x)=k (f x)) :
    obsEq U (h ∘ f) (k ∘ g) := by
  intro x hx; simp only [Function.comp_apply]; rw [← he x hx,hd x hx]

theorem aggregate_congr (a b : I → ℝ) (v w : I → F)
    (ha : a=b) (hv : v=w) : avg Finset.univ a v=avg Finset.univ b w := by
  subst b; subst w; rfl

def valueMap (v : I → F) : (I → ℝ) →ₗ[ℝ] F where
  toFun a := ∑ j,a j • v j
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul,Finset.smul_sum]

def sumMap : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ j,a j
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

def augmented (v : I → F) : (I → ℝ) →ₗ[ℝ] F × ℝ :=
  (valueMap v).prod sumMap
def invisible (v : I → F) : Submodule ℝ (I → ℝ) := LinearMap.ker (augmented v)

theorem invisible_iff (v : I → F) (b : I → ℝ) :
    b ∈ invisible v ↔ valueMap v b=0 ∧ (∑ j,b j)=0 := by
  change (valueMap v b,∑ j,b j)=(0,0) ↔ _
  simp

theorem equal_aggregate_iff (v : I → F) (a b : I → ℝ)
    (ha : ∑ j,a j=1) (hb : ∑ j,b j=1) :
    valueMap v b=valueMap v a ↔ b-a∈invisible v := by
  rw [invisible_iff,map_sub,sub_eq_zero]
  constructor
  · intro h
    refine ⟨h,?_⟩
    simp [Finset.sum_sub_distrib,ha,hb]
  · exact fun h => h.1

theorem invisible_project (v : I → F) (O : F →ₗ[ℝ] Y) :
    invisible v ≤ invisible (fun j=>O (v j)) := by
  intro b hb
  rw [invisible_iff] at hb ⊢
  refine ⟨?_,hb.2⟩
  have he : valueMap (fun j=>O (v j)) b=O (valueMap v b) := by
    simp [valueMap,map_sum,map_smul]
  rw [he,hb.1,map_zero]

theorem invisible_project_eq_iff (v : I → F) (O : F →ₗ[ℝ] Y) :
    invisible v=invisible (fun j=>O (v j)) ↔
      ∀ b : I → ℝ, (∑ j,b j)=0 → O (valueMap v b)=0 → valueMap v b=0 := by
  have he (b : I → ℝ) : valueMap (fun j=>O (v j)) b=O (valueMap v b) := by
    simp [valueMap,map_sum,map_smul]
  constructor
  · intro h b hs hO
    have hb : b∈invisible (fun j=>O (v j)) := (invisible_iff _ _).2 ⟨by rw [he,hO],hs⟩
    rw [← h] at hb
    exact ((invisible_iff _ _).1 hb).1
  · intro h
    apply le_antisymm (invisible_project v O)
    intro b hb
    rw [invisible_iff,he] at hb
    exact (invisible_iff _ _).2 ⟨h b hb.2 hb.1,hb.2⟩

theorem compensation_exact (a b : I → ℝ) (v w : I → F) :
    avg Finset.univ b w=avg Finset.univ a v ↔
      avg Finset.univ b (fun j=>w j-v j) =
        -avg Finset.univ (fun j=>b j-a j) v := by
  have h := avg_sub_left Finset.univ a b v w
  constructor
  · intro e
    rw [e,sub_self] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  · intro e
    rw [e,neg_add_cancel] at h
    exact sub_eq_zero.mp h

def compensate (a b : I → ℝ) (v : I → F) : I → F :=
  fun j=>v j-avg Finset.univ (fun k=>b k-a k) v

theorem compensation_exists (a b : I → ℝ) (v : I → F)
    (hb : A04.mass Finset.univ b=1) :
    avg Finset.univ b (compensate a b v)=avg Finset.univ a v := by
  apply (compensation_exact a b v _).2
  have he : (fun j=>compensate a b v j-v j) =
      fun _=>-avg Finset.univ (fun k=>b k-a k) v := by
    funext j; unfold compensate; abel
  rw [he,avg_const _ _ hb]

theorem tangent_compensation (a b : I → ℝ) (v : I → F) (ha : A04.mass Finset.univ a=1) :
    avg Finset.univ a (fun _=>-avg Finset.univ b v)+avg Finset.univ b v=0 := by
  rw [avg_const _ _ ha,neg_add_cancel]

theorem projected_delta (z z' : F) (O O' : F →ₗ[ℝ] Y) (b b' : Y) :
    (O' z'+b')-(O z+b) =
      O (z'-z)+(O'-O) z+(O'-O) (z'-z)+(b'-b) := by
  simp only [LinearMap.sub_apply,map_sub]
  abel

end
end LTIntRelease.LTabs.A05
