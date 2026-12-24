/- Formation and reuse of semantic structures.
In the paper: Sections 6.4, 6.7, 7.2.
Related paper statements: Definition 602, Theorem 639, Proposition 644, Definition 686. -/
import LTIntRelease.Chapter06.Core.SignedKR

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace InnerProductSpace
noncomputable section

section Parseval
variable {X I H : Type*} [Fintype X] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def basisSynthesis (h : I→X→ℝ) (a : I→H) (x : X) : H :=
  ∑ i,h i x • a i

-- Isometry on the actual finite weighted orthonormal span.
theorem basisSynthesis_energy (mu : X→ℝ) (h : I→X→ℝ)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (a : I→H) :
    (∑ x,mu x*‖basisSynthesis h a x‖^2)=∑ i,‖a i‖^2 := by
  classical
  calc
    _ = ∑ x,∑ i,∑ j,(mu x*h i x*h j x)*⟪a i,a j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro x hx
      unfold basisSynthesis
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

theorem basisSynthesis_coefficient (mu : X→ℝ) (h : I→X→ℝ)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (a : I→H) (i : I) :
    basisCoeff mu h (basisSynthesis h a) i=a i := by
  classical
  unfold basisCoeff weightedMean basisSynthesis
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hortho]
  simp

theorem basisProject_idempotent (mu : X→ℝ) (h : I→X→ℝ)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→H) :
    basisProject mu h (basisProject mu h F)=basisProject mu h F := by
  funext x
  change basisSynthesis h (basisCoeff mu h (basisSynthesis h (basisCoeff mu h F))) x=
    basisSynthesis h (basisCoeff mu h F) x
  rw [show basisCoeff mu h (basisSynthesis h (basisCoeff mu h F)) = basisCoeff mu h F from funext (basisSynthesis_coefficient mu h hortho _)]

theorem basisProject_norm_isometry (mu : X→ℝ) (h : I→X→ℝ)
    (hm : ∀ x,0≤ mu x)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→H) :
    weightedRMS mu (basisProject mu h F)=weightedRMS (fun _ : I=>1) (basisCoeff mu h F) := by
  have hs : weightedRMS mu (basisProject mu h F)^2=
      weightedRMS (fun _ : I=>1) (basisCoeff mu h F)^2 := by
    rw [weightedRMS_sq _ _ hm,weightedRMS_sq _ _ (fun _=>zero_le_one)]
    change (∑ x,mu x*‖basisSynthesis h (basisCoeff mu h F) x‖^2)=_
    simpa using basisSynthesis_energy mu h hortho (basisCoeff mu h F)
  nlinarith [weightedRMS_nonneg mu (basisProject mu h F),
    weightedRMS_nonneg (fun _ : I=>1) (basisCoeff mu h F)]

end Parseval

section Context
variable {X I C H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open scoped Classical in
def contextCenterMap (nu : C→ℝ) : (C→H)→ₗ[ℝ] PiLp 2 (fun _ : C=>H) :=
  (weightedL2Map nu).comp
    ({toFun := fun f c=>weightedCenter nu f c,
      map_add' := by intro f g; funext c; exact (centerAtMap nu c).map_add f g,
      map_smul' := by
       intro r f
       funext c
       change weightedCenter nu (r • f) c = r • weightedCenter nu f c
       exact (centerAtMap nu c).map_smul r f} : (C→H)→ₗ[ℝ] (C→H))

theorem basisCoeff_contextCenter (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F : X→C→H) (i : I) :
    basisCoeff mu h (fun x=>contextCentered nu (F x)) i=
      contextCentered nu (fun c=>basisCoeff mu h (fun x=>F x c) i) := by
  classical
  change weightedMean (fun x=>mu x*h i x) (fun x=>contextCenterMap nu (F x))=
    contextCenterMap nu (fun c=>weightedMean (fun x=>mu x*h i x) (fun x=>F x c))
  rw [weightedMean_linear]
  apply congrArg (contextCenterMap nu)
  funext c
  exact weightedMean_context_eval _ F c

-- Q_U is explicitly synthesized on the declared span. Orthogonality,
-- idempotence and norm equality are not postulated scalar diagnostics.
/- Paper: Definition 602 "Two differences" (Section 6.4);
   Definition 686 "Projection of a record" (Section 7.2). -/
def directionalProjection (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F : X→C→H) : X→PiLp 2 (fun _ : C=>H) :=
  basisProject mu h (fun x=>contextCentered nu (F x))

theorem directionalProjection_norm (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hm : ∀ x,0≤ mu x)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→C→H) :
    weightedRMS mu (directionalProjection mu h nu F)=‖directionalTable mu h nu F‖ := by
  unfold directionalProjection
  rw [basisProject_norm_isometry mu h hm hortho]
  unfold directionalTable weightedRMS
  apply congrArg norm
  apply congrArg (weightedL2 (fun _ : I => 1))
  funext i
  exact basisCoeff_contextCenter mu h nu F i

end Context

section Correction
variable {X I C D E H : Type*} [Fintype X] [Fintype I] [DecidableEq I] [Fintype C]
  [Fintype D] [DecidableEq D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem residualDirection_first_moment_zero (mu : X→ℝ) (h : I→X→ℝ)
    (R : X→D) (e : D→E) (i : I)
    (hr : weightedMean (fun x=>mu x*h i x) (fun x=>e (R x))=0) :
    weightedMean (residualDirection mu (h i) R) e=0 := by
  -- The underlying pushforward identity is purely linear; prove
  -- directly here since E need not carry an inner product.
  classical
  unfold residualDirection residualLaw classMass classSum weightedMean
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  have he : (∑ x,∑ d,(if R x=d then mu x*h i x else 0) • e d)=
      ∑ x,(mu x*h i x) • e (R x) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [ite_smul]
  rw [he]
  exact hr

/- Paper: Theorem 639 "Repeated recognition after deletion" (Section 6.7). -/
theorem directional_affine_common_cancel
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (r : X→E)
    (hr : ∀ i,weightedMean (fun x=>mu x*h i x) r=0)
    (b : C→H) (A : C→E→ₗ[ℝ] H) (common : X→H)
    (F rem : X→C→H)
    (he : ∀ x c,F x c=b c+A c (r x)+common x+rem x c) :
    directionalTable mu h nu F=directionalTable mu h nu rem := by
  unfold directionalTable
  classical
  apply congrArg (weightedL2 (fun _ : I => 1))
  funext i
  let p := fun x=>mu x*h i x
  have hf : ∀ c,basisCoeff mu h (fun x=>F x c) i=
      weightedMean p common+basisCoeff mu h (fun x=>rem x c) i := by
    intro c
    change weightedMean p (fun x=>F x c)=weightedMean p common+weightedMean p (fun x=>rem x c)
    have hF : (fun x=>F x c)=fun x=>b c+A c (r x)+common x+rem x c := funext fun x=>he x c
    rw [hF]
    have hs : weightedMean p (fun x=>b c+A c (r x)+common x+rem x c)=
        (∑ x,p x) • b c+weightedMean p (fun x=>A c (r x))+
          weightedMean p common+weightedMean p (fun x=>rem x c) := by
      unfold weightedMean
      simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul]
    rw [hs,show (∑ x,p x)=0 from hc i,zero_smul,
      weightedMean_linear,hr i,map_zero,add_zero,zero_add]
  simp_rw [hf]
  unfold contextCentered
  apply congrArg (weightedL2 nu)
  funext c
  have hcenter := weightedCenter_affine nu hn1
    (fun d=>basisCoeff mu h (fun x=>rem x d) i)
    (LinearMap.id : H→ₗ[ℝ] H) (weightedMean p common) c
  simpa [add_comm] using hcenter

-- The estimate for the actual mixed reader with an arbitrary declared U;
-- no full-class conditional-mean hypothesis is imposed here.
/- Paper: Proposition 644 "Estimate by directions" (Section 6.7). -/
theorem actual_directed_transport_corrected
    (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (hm : ∀ x,0≤ mu x)
    (hortho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hc : ∀ i,∑ x,mu x*h i x=0)
    (r : X→E) (hr : ∀ i,weightedMean (fun x=>mu x*h i x) r=0)
    (R : X→D) (e : D→E) (he : ∀ x,e (R x)=r x)
    (F : X→C→H) (G : C→D→H)
    (b : C→H) (A : C→E→ₗ[ℝ] H) (common : X→H)
    (hF : ∀ x c,F x c=b c+A c (r x)+common x+G c (R x))
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j)) :
    weightedRMS mu (directionalProjection mu h nu F)≤
      Real.sqrt (∑ i,(signedKR (residualDirection mu (h i) R) e)^2)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  rw [directionalProjection_norm mu h nu hm hortho F,
    directional_affine_common_cancel mu h nu hn1 hc r hr b A common F
      (fun x c=>G c (R x)) hF]
  exact directed_transport_bound mu h nu hc hn hn1 R e G L hL hlip

end Correction

section Infimum
-- Both the admissible correction and basis sets must be nonempty.
-- The scientific infimum is taken only after every such bound is proved.
theorem directed_two_infima (rho : ℝ) (W B : Set ℝ)
    (hW : W.Nonempty) (hB : B.Nonempty)
    (hW0 : ∀ w∈W,0≤w) (hB0 : ∀ b∈B,0≤b)
    (h : ∀ w∈W,∀ b∈B,rho≤w*b) :
    rho≤sInf W*sInf B := by
  have hb0 : 0≤sInf B := le_csInf hB hB0
  have hh : ∀ w∈W,rho≤sInf B*w := by
    intro w hw
    have h' := transport_infimum rho w (hW0 w hw) B hB (h w hw)
    simpa [mul_comm] using h'
  have h' := transport_infimum rho (sInf B) hb0 W hW hh
  simpa [mul_comm] using h'

end Infimum
end
end LTIntRelease.LTInt.P05
