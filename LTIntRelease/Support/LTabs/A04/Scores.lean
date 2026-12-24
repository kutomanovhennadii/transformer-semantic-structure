/- Shared formal support for the paper results.
In the paper: Section 1.4.
Related paper statements: Proposition 58. -/
import LTIntRelease.Support.LTabs.A04.Differential

namespace LTIntRelease.LTabs.A04
open scoped BigOperators
noncomputable section
variable {Q K F : Type*} [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup K] [Module ℝ K] [AddCommGroup F] [Module ℝ F]

/- Paper: Proposition 58 "Difference and differential of the projection" (Section 1.4). -/
theorem affine_delta (W W' : Q →ₗ[ℝ] F) (x x' : Q) (b b' : F) :
    (W' x'+b')-(W x+b)=
      W (x'-x)+(W'-W) x+(W'-W) (x'-x)+(b'-b) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

theorem bilinear_delta (B : Q →ₗ[ℝ] K →ₗ[ℝ] ℝ)
    (q q' : Q) (k k' : K) (c b b' : ℝ) :
    c*B q' k'+b'-(c*B q k+b)=
      c*(B (q'-q) k+B q (k'-k)+B (q'-q) (k'-k))+(b'-b) := by
  simp only [map_sub,LinearMap.sub_apply]
  ring

section Continuous
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/- Paper: Proposition 58 "Difference and differential of the projection" (Section 1.4). -/
theorem affine_hasFDerivAt (W : E → X →L[ℝ] Y)
    (dW : E →L[ℝ] X →L[ℝ] Y) (x : E → X) (dx : E →L[ℝ] X)
    (b : E → Y) (db : E →L[ℝ] Y) (p : E)
    (hW : HasFDerivAt W dW p) (hx : HasFDerivAt x dx p)
    (hb : HasFDerivAt b db p) :
    ∃ L : E →L[ℝ] Y, HasFDerivAt (fun t => W t (x t)+b t) L p ∧
      ∀ h, L h = W p (dx h)+dW h (x p)+db h := by
  have hd := (hW.clm_apply hx).add hb
  refine ⟨_,hd,?_⟩
  intro h
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]

theorem score_hasFDerivAt (B : X →L[ℝ] Y →L[ℝ] ℝ)
    (q : E → X) (k : E → Y) (dq : E →L[ℝ] X) (dk : E →L[ℝ] Y)
    (b : E → ℝ) (db : E →L[ℝ] ℝ) (x : E) (c : ℝ)
    (hq : HasFDerivAt q dq x) (hk : HasFDerivAt k dk x)
    (hb : HasFDerivAt b db x) :
    ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun t => c*B (q t) (k t)+b t) L x ∧
      ∀ h, L h=c*(B (dq h) (k x)+B (q x) (dk h))+db h := by
  have hB := B.hasFDerivAt.comp x hq
  have H := ((hB.clm_apply hk).const_mul c).add hb
  refine ⟨_,H,?_⟩
  intro h
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Function.comp_apply]
  ring

theorem score_chain (S : X → ℝ) (dS : X →L[ℝ] ℝ)
    (g : E → X) (dg : E →L[ℝ] X) (x : E)
    (hS : HasFDerivAt S dS (g x)) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun y => S (g y)) (dS.comp dg) x := hS.comp x hg

theorem shared_chain (g : E →L[ℝ] X) (H : X → Y)
    (dH : X →L[ℝ] Y) (x : E) (h : HasFDerivAt H dH (g x)) :
    HasFDerivAt (fun z => H (g z)) (dH.comp g) x :=
  h.comp x g.hasFDerivAt

end Continuous
end
end LTIntRelease.LTabs.A04
