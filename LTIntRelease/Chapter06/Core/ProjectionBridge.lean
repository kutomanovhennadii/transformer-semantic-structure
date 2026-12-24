/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
/- Formation and reuse of semantic structures. -/
import LTIntRelease.Chapter06.Core.ReuseGraph

namespace LTIntRelease.LTInt.P05
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

section Projection
variable {X S C H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype C] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Exact isometry of lifting a class-indexed response to the physical
-- recipient space. No assumption of uniform class masses.
theorem class_lift_rms (sigma : X→S) (mu : X→ℝ)
    (hmu : ∀ x,0≤ mu x) (f : S→H) :
    weightedRMS mu (fun x=>f (sigma x)) =
      weightedRMS (classMass sigma mu) f := by
  have hp : ∀ s,0≤classMass sigma mu s := by
    intro s
    unfold classMass classSum
    exact Finset.sum_nonneg (fun x _=>by split <;> simp [hmu x])
  have he : weightedRMS mu (fun x=>f (sigma x))^2 =
      weightedRMS (classMass sigma mu) f^2 := by
    rw [weightedRMS_sq _ _ hmu,weightedRMS_sq _ _ hp]
    exact classSum_mul_right sigma mu (fun s=>‖f s‖^2)
  nlinarith [weightedRMS_nonneg mu (fun x=>f (sigma x)),
    weightedRMS_nonneg (classMass sigma mu) f]

-- The conditional averaging and centered operations are linear. This
-- allows the context embedding and class averaging to commute exactly.
theorem weightedL2_linear_add (p : S→ℝ) (f g : S→H) :
    weightedL2 p (f+g)=weightedL2 p f+weightedL2 p g :=
  weightedL2_add p f g

theorem weightedL2_linear_smul (p : S→ℝ) (a : ℝ) (f : S→H) :
    weightedL2 p (a • f)=a • weightedL2 p f := by
  ext s
  simp only [weightedL2_apply,Pi.smul_apply,PiLp.smul_apply,smul_smul]
  rw [mul_comm]

def weightedL2Map (p : S→ℝ) :
    (S→H) →ₗ[ℝ] PiLp 2 (fun _ : S=>H) where
  toFun := weightedL2 p
  map_add' := weightedL2_linear_add p
  map_smul' := weightedL2_linear_smul p

-- Evaluate the same averaged table in a specific context coordinate.
-- Proof is explicit, so no unproved identification of tensor norms.
theorem weightedMean_context_eval (p : S→ℝ) (F : S→C→H) (c : C) :
    weightedMean p F c=weightedMean p (fun s=>F s c) := by
  simp [weightedMean,Finset.sum_apply,Pi.smul_apply]

theorem classAverage_context_eval (sigma : X→S) (mu : X→ℝ)
    (F : X→C→H) (s : S) (c : C) :
    classAverage sigma mu F s c=classAverage sigma mu (fun x=>F x c) s := by
  classical
  unfold classAverage classSum
  simp only [Pi.smul_apply,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : sigma x=s <;> simp [he]

theorem weightedCenter_context_eval (p : S→ℝ) (F : S→C→H) (s : S) (c : C) :
    weightedCenter p F s c=weightedCenter p (fun t=>F t c) s := by
  simp only [weightedCenter,Pi.sub_apply,weightedMean_context_eval]

-- The class/context expression rawQ and the weighted L2 class-table
-- projection in ReuseBounds are the SAME coordinates, not two independently
-- selected projections. This is the exact tensor representation bridge.
theorem rawQ_weighted_class_table (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (F : X→C→H) (s : S) :
    weightedCenter (classMass sigma mu)
      (classAverage sigma mu (fun x=>contextCentered nu (F x))) s =
      weightedL2 nu (rawQ sigma mu nu F s) := by
  let G : X→C→H := fun x=>weightedCenter nu (F x)
  classical
  let L := weightedL2Map (H:=H) nu
  change weightedCenter (classMass sigma mu)
    (classAverage sigma mu (fun x=>L (G x))) s=_
  have he : (classAverage sigma mu (fun x=>L (G x))) =
      fun t=>L (classAverage sigma mu G t) := by
    funext t
    exact classAverage_linear sigma mu G L t
  rw [he,weightedCenter_linear]
  change L _ = L (rawQ sigma mu nu F s)
  apply congrArg L
  funext c
  rw [weightedCenter_context_eval]
  unfold rawQ
  congr 1
  funext t
  exact classAverage_context_eval sigma mu G t c

-- Pullback of the full centered projected table preserves its norm.
theorem rawQ_lift_norm (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hmu : ∀ x,0≤ mu x) (F : X→C→H) :
    weightedRMS mu (fun x=>weightedL2 nu (rawQ sigma mu nu F (sigma x))) =
      weightedRMS (classMass sigma mu)
        (fun s=>weightedCenter (classMass sigma mu)
          (classAverage sigma mu (fun x=>contextCentered nu (F x))) s) := by
  rw [class_lift_rms sigma mu hmu (fun s => weightedL2 nu (rawQ sigma mu nu F s))]
  congr 1
  funext s
  exact (rawQ_weighted_class_table sigma mu nu F s).symm

-- Q is zero for a table depending only on the context. This also shows
-- that the response averaged over receivers of a bypass carries no
-- value content, even when the bypass has a nonzero natural Q.
theorem rawQ_context_only (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hmu1 : ∑ x,mu x=1) (hm : ∀ s,classMass sigma mu s≠0)
    (g : C→H) (s : S) (c : C) :
    rawQ sigma mu nu (fun _=>g) s c=0 := by
  unfold rawQ
  have he : (fun t=>classAverage sigma mu
        (fun _=>weightedCenter nu g c) t) =
      fun _ : S=>weightedCenter nu g c := by
    funext t
    exact classAverage_class_function sigma mu
      (fun _=>weightedCenter nu g c) t (hm t)
  rw [he]
  have hp1 : ∑ t,classMass sigma mu t=1 := by
    rw [classMass_total sigma mu,hmu1]
  exact congrFun (fixed_value_constant_response (classMass sigma mu)
    hp1 (weightedCenter nu g c)) s

theorem rawQ_receiver_only (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ)
    (hnu1 : ∑ c,nu c=1) (f : X→H) (s : S) (c : C) :
    rawQ sigma mu nu (fun x _=>f x) s c=0 := by
  unfold rawQ
  have he : ∀ x,weightedCenter nu (fun _ : C=>f x) c=0 := by
    intro x
    unfold weightedCenter weightedMean
    rw [← Finset.sum_smul,hnu1,one_smul,sub_self]
  simp_rw [he]
  simp [classAverage,classSum,weightedCenter,weightedMean]

end Projection
end
end LTIntRelease.LTInt.P05
