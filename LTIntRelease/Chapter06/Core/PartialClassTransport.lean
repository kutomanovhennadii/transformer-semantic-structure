/- Formation and reuse of semantic structures.
In the paper: Appendix G.4.
Related paper statements: Proposition 835. -/
import LTIntRelease.Chapter06.Core.DirectionalProjection

namespace LTIntRelease.LTInt.P05
open Finset Set
open scoped BigOperators RealInnerProductSpace
noncomputable section

section SameSpan
variable {X I J H : Type*} [Fintype X] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Expansion coefficients are uniquely determined by orthonormality.
theorem scalar_span_expansion (mu : X→ℝ) (h : I→X→ℝ)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (v : X→ℝ) (hv : ∃ a : I→ℝ,v=basisSynthesis h a) :
    v=basisSynthesis h (basisCoeff mu h v) := by
  obtain ⟨a,ha⟩ := hv
  have he : basisCoeff mu h v=a := by
    funext i
    rw [ha]
    exact basisSynthesis_coefficient mu h ho a i
  rw [he]
  exact ha

theorem basisCoeff_test_expansion (mu : X→ℝ) (h : I→X→ℝ)
    (v : X→ℝ) (a : I→ℝ) (hv : v=basisSynthesis h a) (F : X→H) :
    weightedMean (fun x=>mu x*v x) F=∑ i,a i • basisCoeff mu h F i := by
  rw [hv]
  unfold basisCoeff weightedMean basisSynthesis
  simp only [smul_eq_mul,Finset.mul_sum,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [smul_smul]
  congr 1
  ring

-- Equality of orthogonal projectors, not equality of two fitted scores.
theorem basisProject_same_span (mu : X→ℝ) (h : I→X→ℝ) (g : J→X→ℝ)
    (hh : ∀ i k,(∑ x,mu x*h i x*h k x)=if i=k then 1 else 0)
    (hg : ∀ j k,(∑ x,mu x*g j x*g k x)=if j=k then 1 else 0)
    (hspan : ∀ i,∃ a : J→ℝ,h i=basisSynthesis g a)
    (gspan : ∀ j,∃ a : I→ℝ,g j=basisSynthesis h a)
    (F : X→H) :
    basisProject mu h F=basisProject mu g F := by
  let A := fun i j=>∑ x,mu x*h i x*g j x
  have ha : ∀ i, h i=basisSynthesis g (A i) := by
    intro i
    have he := scalar_span_expansion mu g hg (h i) (hspan i)
    have hc : basisCoeff mu g (h i)=A i := by
      funext j
      unfold basisCoeff weightedMean
      dsimp [A]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rwa [hc] at he
  have hb : ∀ j,g j=basisSynthesis h (fun i=>A i j) := by
    intro j
    have he := scalar_span_expansion mu h hh (g j) (gspan j)
    exact he
  have hc : ∀ i,basisCoeff mu h F i=∑ j,A i j • basisCoeff mu g F j :=
    fun i=>basisCoeff_test_expansion mu g (h i) (A i) (ha i) F
  funext x
  unfold basisProject
  simp_rw [hc,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_smul]
  have he := congrFun (hb j) x
  unfold basisSynthesis at he
  simp only [smul_eq_mul] at he
  rw [← he]

end SameSpan

section ClassRestriction
variable {X S I H : Type*} [Fintype X] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem lifted_class_coefficient (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (hm : ∀ s,classMass sigma mu s≠0) (F : X→H) (i : I) :
    basisCoeff mu (fun j x=>k j (sigma x)) F i=
      basisCoeff (classMass sigma mu) k (classAverage sigma mu F) i := by
  unfold basisCoeff weightedMean
  calc
    _ = ∑ s,classSum sigma (fun x=>(mu x*k i (sigma x)) • F x) s :=
      (classSum_total sigma _).symm
    _ = ∑ s,k i s • classSum sigma (fun x=>mu x • F x) s := by
      apply Finset.sum_congr rfl
      intro s hs
      unfold classSum
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : sigma x=s
      · simp only [h,if_true,smul_smul]
        rw [mul_comm]
      · simp [h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← classAverage_mass sigma mu F s (hm s),smul_smul,mul_comm]

theorem lifted_class_orthonormal (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0) :
    ∀ i j,(∑ x,mu x*k i (sigma x)*k j (sigma x))=if i=j then 1 else 0 := by
  intro i j
  calc
    _ = ∑ x,mu x*(k i (sigma x)*k j (sigma x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ s,classMass sigma mu s*(k i s*k j s) :=
      classSum_mul_right sigma mu (fun s=>k i s*k j s)
    _ = _ := by
      simp_rw [← mul_assoc]
      exact ho i j

theorem lifted_class_centered (sigma : X→S) (mu : X→ℝ) (k : I→S→ℝ)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0) :
    ∀ i,∑ x,mu x*k i (sigma x)=0 := by
  intro i
  rw [classSum_mul_right sigma mu (k i)]
  exact hc i

-- The estimate compares the partial U with the full class projector
-- of the SAME table. It requires no classwise vanishing of residual.
theorem partial_class_projection_bound (sigma : X→S) (mu : X→ℝ)
    (k : I→S→ℝ) (hmu : ∀ x,0≤ mu x)
    (hm : ∀ s,0<classMass sigma mu s)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (F : X→H) :
    weightedRMS mu (basisProject mu (fun i x=>k i (sigma x)) F)≤
      weightedRMS (classMass sigma mu)
        (weightedCenter (classMass sigma mu) (classAverage sigma mu F)) := by
  let p := classMass sigma mu
  let f := classAverage sigma mu F
  have he : basisCoeff mu (fun i x=>k i (sigma x)) F=basisCoeff p k f := by
    funext i
    exact lifted_class_coefficient sigma mu k (fun s=>(hm s).ne') F i
  rw [basisProject_norm_isometry mu _ hmu (lifted_class_orthonormal sigma mu k ho),he]
  have hs := basis_energy_le_variance p k (fun s=>(hm s).le) hc ho f
  change (∑ i,‖basisCoeff p k f i‖^2)≤_ at hs
  have hh : weightedRMS (fun _ : I=>1) (basisCoeff p k f)^2≤
      weightedRMS p (weightedCenter p f)^2 := by
    rw [weightedRMS_sq _ _ (fun _=>zero_le_one),
      weightedRMS_sq _ _ (fun s=>(hm s).le)]
    simpa using hs
  nlinarith [weightedRMS_nonneg (fun _ : I=>1) (basisCoeff p k f),
    weightedRMS_nonneg p (weightedCenter p f)]

end ClassRestriction

section GeneralR
variable {X S I C D E H : Type*}
  [Fintype X] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  [Fintype C] [Fintype D] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- R for partial U: cancel using P_U r=0 BEFORE using the full-class
-- contraction. E[r|S]=0 is neither needed nor inferred.
/- Paper: Proposition 835 "Recovery of the joint distribution" (Appendix G.4). -/
theorem partialU_transport_corrected
    (sigma : X→S) (mu : X→ℝ) (nu : C→ℝ) (k : I→S→ℝ)
    (hmu : ∀ x,0≤ mu x) (hmu1 : ∑ x,mu x=1)
    (hn : ∀ c,0≤nu c) (hn1 : ∑ c,nu c=1)
    (hm : ∀ s,0<classMass sigma mu s)
    (hc : ∀ i,∑ s,classMass sigma mu s*k i s=0)
    (ho : ∀ i j,(∑ s,classMass sigma mu s*k i s*k j s)=if i=j then 1 else 0)
    (R : X→D) (e : D→E)
    (hr : ∀ i,weightedMean (fun x=>mu x*k i (sigma x)) (fun x=>e (R x))=0)
    (F : X→C→H) (G : C→D→H) (b : C→H) (A : C→E→ₗ[ℝ] H)
    (common : X→H)
    (hF : ∀ x c,F x c=b c+A c (e (R x))+common x+G c (R x))
    (L : C→ℝ) (hL : ∀ c,0≤L c)
    (hlip : ∀ c i j,‖G c i-G c j‖≤L c*dist (e i) (e j)) :
    weightedRMS mu (directionalProjection mu (fun i x=>k i (sigma x)) nu F)≤
      Real.sqrt (∑ s,classMass sigma mu s*(conditionalW1 mu sigma R e s)^2)*
      Real.sqrt (∑ c,nu c*(L c)^2) := by
  let h := fun i x=>k i (sigma x)
  let rem := fun x c=>G c (R x)
  have hho := lifted_class_orthonormal sigma mu k ho
  have hhc := lifted_class_centered sigma mu k hc
  rw [directionalProjection_norm mu h nu hmu hho F,
    directional_affine_common_cancel mu h nu hn1 hhc (fun x=>e (R x))
      hr b A common F rem hF,
    ← directionalProjection_norm mu h nu hmu hho rem]
  have hpart := partial_class_projection_bound sigma mu k hmu hm hc ho
    (fun x=>contextCentered nu (rem x))
  change weightedRMS mu (directionalProjection mu h nu rem)≤
    ‖projectedTable sigma mu nu rem‖ at hpart
  exact hpart.trans (actual_projected_transport sigma mu nu hmu hmu1 hn hn1 hm R e G L hL hlip)

end GeneralR
end
end LTIntRelease.LTInt.P05
