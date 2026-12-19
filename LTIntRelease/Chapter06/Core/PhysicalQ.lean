/- Formation and reuse of semantic structures.
Related numbered paper statements: 477. -/
import LTIntRelease.Chapter06.Core.ConditionalUse

namespace LTIntRelease.LTInt.P05

open Finset

open scoped BigOperators RealInnerProductSpace InnerProductSpace

noncomputable section

section QTables

variable {X I C E H : Type*} [Fintype X] [Fintype I] [Fintype C]
  [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem directionalTable_apply (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (F : X→C→H) (i : I) (c : C) :
    directionalTable mu h nu F i c=
      Real.sqrt (nu c) • weightedCenter nu (fun d=>basisCoeff mu h (fun x=>F x d) i) c := by
  simp [directionalTable,contextCentered,weightedL2_apply]

theorem directionalTable_add (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (F G : X→C→H) :
    directionalTable mu h nu (fun x c=>F x c+G x c)=
      directionalTable mu h nu F+directionalTable mu h nu G := by
  ext i c
  simp only [PiLp.add_apply,directionalTable_apply,basisCoeff,weightedCenter,weightedMean,
    smul_add,Finset.sum_add_distrib,smul_sub]
  abel

theorem directionalTable_sub (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (F G : X→C→H) :
    directionalTable mu h nu (fun x c=>F x c-G x c)=
      directionalTable mu h nu F-directionalTable mu h nu G := by
  ext i c
  simp [directionalTable_apply,basisCoeff,weightedCenter,weightedMean,
    smul_sub,Finset.sum_sub_distrib]
  <;> abel

theorem directionalTable_context_only (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hc : ∀ i,∑ x,mu x*h i x=0) (F : C→H) :
    directionalTable mu h nu (fun _=>F)=0 := by
  have hb (i : I) (c : C) : basisCoeff mu h (fun _=>F c) i=0 := by
    unfold basisCoeff weightedMean
    rw [← Finset.sum_smul,hc i,zero_smul]
  ext i c
  simp [directionalTable_apply,hb,weightedCenter,weightedMean]

theorem directionalTable_fixed_linear (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (L : E→ₗ[ℝ] H) (F : X→C→E) (i : I) (c : C) :
    directionalTable mu h nu (fun x d=>L (F x d)) i c=
      L (directionalTable mu h nu F i c) := by
  simp only [directionalTable_apply,basisCoeff,weightedCenter,weightedMean,
    map_smul,map_sub,map_sum]

theorem directionalTable_linear_bound (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (L : E→L[ℝ] H) (F : X→C→E) :
    ‖directionalTable mu h nu (fun x c=>L (F x c))‖≤
      ‖L‖*‖directionalTable mu h nu F‖ := by
  have hs : ‖directionalTable mu h nu (fun x c=>L (F x c))‖^2≤
      (‖L‖*‖directionalTable mu h nu F‖)^2 := by
    rw [mul_pow]
    simp only [PiLp.norm_sq_eq_of_L2]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro c hc
    have heq : directionalTable mu h nu (fun x d=>L (F x d)) i c =
        L (directionalTable mu h nu F i c) :=
      directionalTable_fixed_linear mu h nu L.toLinearMap F i c
    rw [heq]
    change ‖L (directionalTable mu h nu F i c)‖^2≤
      ‖L‖^2*‖directionalTable mu h nu F i c‖^2
    have he := L.le_opNorm (directionalTable mu h nu F i c)
    have hn := mul_nonneg (norm_nonneg L) (norm_nonneg (directionalTable mu h nu F i c))
    calc
      _ ≤ (‖L‖*‖directionalTable mu h nu F i c‖)^2 := by
        nlinarith [norm_nonneg (L (directionalTable mu h nu F i c))]
      _ = _ := by ring
  nlinarith [norm_nonneg (directionalTable mu h nu (fun x c=>L (F x c))),
    mul_nonneg (norm_nonneg L) (norm_nonneg (directionalTable mu h nu F))]

theorem directionalTable_linear_zero (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (L : E→ₗ[ℝ] H) (F : X→C→E)
    (hz : directionalTable mu h nu F=0) :
    directionalTable mu h nu (fun x c=>L (F x c))=0 := by
  ext i c
  rw [directionalTable_fixed_linear, hz]
  simp

theorem directionalTable_contraction (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hmu : ∀ x,0≤ mu x) (hn : ∀ c,0≤nu c)
    (hn1 : ∑ c,nu c=1)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→C→H) :
    ‖directionalTable mu h nu F‖≤weightedRMS mu (fun x=>weightedL2 nu (F x)) := by
  rw [← directionalProjection_norm mu h nu hmu ho F]
  exact directionalProjection_full_contraction mu h nu hmu hn hn1 ho F

-- Unweighted physical Q coordinates. No division by sqrt(mu) or sqrt(nu).

def rawDirectionalQ (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F : X→C→H) (x : X) (c : C) : H :=
  ∑ i,h i x • weightedCenter nu (fun d=>basisCoeff mu h (fun y=>F y d) i) c

theorem rawDirectionalQ_weighted (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (F : X→C→H) (x : X) :
    weightedL2 nu (rawDirectionalQ mu h nu F x)=
      directionalProjection mu h nu F x := by
  rw [directionalProjection_apply]
  classical
  let f := fun i=>weightedCenter nu (fun d=>basisCoeff mu h (fun y=>F y d) i)
  have he : rawDirectionalQ mu h nu F x = ∑ i,h i x • f i := by
    funext c
    simp only [rawDirectionalQ,Finset.sum_apply,Pi.smul_apply,f]
  rw [he]
  change weightedL2Map nu (∑ i,h i x • f i) = _
  simp only [map_sum,map_smul]
  rfl

theorem rawDirectionalQ_zero_of_table_zero (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hn : ∀ c,0<nu c) (F : X→C→H)
    (hz : directionalTable mu h nu F=0) :
    rawDirectionalQ mu h nu F=0 := by
  have hrow (i : I) : contextCentered nu (fun d=>basisCoeff mu h (fun x=>F x d) i)=0 :=
    (weightedL2_zero_iff_coordinates (fun _ : I=>1) (fun _=>zero_lt_one) _).mp hz i
  have hc (i : I) (c : C) :
      weightedCenter nu (fun d=>basisCoeff mu h (fun x=>F x d) i) c=0 :=
    (weightedL2_zero_iff_coordinates nu hn _).mp (hrow i) c
  funext x c
  simp [rawDirectionalQ,hc]

def physicalQHilbert (mu : X→ℝ) (h : I→X→ℝ) (nu : C→ℝ)
    (F : X→C→H) : PiLp 2 (fun _ : X=>PiLp 2 (fun _ : C=>H)) :=
  weightedL2 mu (directionalProjection mu h nu F)

theorem physicalQHilbert_coordinates (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (F : X→C→H) :
    physicalQHilbert mu h nu F=
      weightedL2 mu (fun x=>weightedL2 nu (rawDirectionalQ mu h nu F x)) := by
  unfold physicalQHilbert
  simp_rw [rawDirectionalQ_weighted]

theorem physicalQHilbert_norm (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F : X→C→H) :
    ‖physicalQHilbert mu h nu F‖=‖directionalTable mu h nu F‖ :=
  directionalProjection_norm mu h nu hmu ho F

theorem physicalQHilbert_sub (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (F G : X→C→H) :
    physicalQHilbert mu h nu (fun x c=>F x c-G x c)=
      physicalQHilbert mu h nu F-physicalQHilbert mu h nu G := by
  have hraw : rawDirectionalQ mu h nu (fun x c=>F x c-G x c)=
      fun x c=>rawDirectionalQ mu h nu F x c-rawDirectionalQ mu h nu G x c := by
    funext x c
    simp [rawDirectionalQ,basisCoeff,weightedCenter,weightedMean,
      smul_sub,Finset.sum_sub_distrib]
    <;> abel
  simp only [physicalQHilbert_coordinates,hraw,weightedL2_sub]

theorem physicalQHilbert_inner (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F G : X→C→H) :
    ⟪physicalQHilbert mu h nu F,physicalQHilbert mu h nu G⟫_ℝ=
      ⟪directionalTable mu h nu F,directionalTable mu h nu G⟫_ℝ := by
  have hdiff := physicalQHilbert_norm mu h nu hmu ho (fun x c=>F x c-G x c)
  rw [physicalQHilbert_sub,directionalTable_sub] at hdiff
  have hsq := congrArg (fun r:ℝ=>r^2) hdiff
  dsimp only at hsq
  rw [norm_sub_sq_real,norm_sub_sq_real,physicalQHilbert_norm mu h nu hmu ho F,
    physicalQHilbert_norm mu h nu hmu ho G] at hsq
  linarith

/- Paper statement 477 (partial). -/
theorem directedUse_physicalQ_eq (mu : X→ℝ) (h : I→X→ℝ)
    (nu : C→ℝ) (hmu : ∀ x,0≤ mu x)
    (ho : ∀ i j,(∑ x,mu x*h i x*h j x)=if i=j then 1 else 0)
    (F G : X→C→H) :
    directedUse (physicalQHilbert mu h nu F) (physicalQHilbert mu h nu G)=
      directedUse (directionalTable mu h nu F) (directionalTable mu h nu G) := by
  unfold directedUse
  rw [real_inner_smul_left,real_inner_smul_left,physicalQHilbert_norm mu h nu hmu ho F,
    physicalQHilbert_inner mu h nu hmu ho F G]

end QTables

end

end LTIntRelease.LTInt.P05

