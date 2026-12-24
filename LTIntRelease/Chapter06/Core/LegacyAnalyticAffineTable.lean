/- Formation and reuse of semantic structures.
In the paper: Appendix G.1.
Related paper statements: Lemma 816, Proposition 817. -/
import LTIntRelease.Chapter06.Core.LegacyLinearResource

import Mathlib.Analysis.Analytic.Uniqueness

import Mathlib.Analysis.Analytic.Constructions

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LTIntRelease.LTInt.P05

open Set Filter Matrix

open scoped BigOperators Topology

noncomputable section

section Generic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/- Paper: Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem analytic_minor_no_open_zero (U : Set W) (f : W→ℝ)
    (hu : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U)
    (w : W) (hw : w∈U) (hn : f w≠0) :
    interior (U ∩ {x | f x=0})=∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  have hx' := interior_subset hx
  have he : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (interior_subset hy).2
  exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hu hx'.1 he hw)

/- Paper: Proposition 817 "What a nontrivial minor gives" (Appendix G.1). -/
theorem analytic_joint_minor_no_open_failure (U : Set W) (g m : W→ℝ)
    (hu : IsPreconnected U) (hg : AnalyticOnNhd ℝ g U)
    (hm : AnalyticOnNhd ℝ m U)
    (w : W) (hw : w∈U) (hgw : g w≠0) (hmw : m w≠0) :
    interior (U ∩ {x | g x=0 ∨ m x=0})=∅ := by
  have ha : AnalyticOnNhd ℝ (fun x=>g x*m x) U :=
    fun x hx=>(hg x hx).fun_mul (hm x hx)
  have he : {x | g x=0 ∨ m x=0}={x | g x*m x=0} := by
    ext x
    exact mul_eq_zero.symm
  rw [he]
  exact analytic_minor_no_open_zero U _ hu ha w hw (mul_ne_zero hgw hmw)

-- The nonzero determinant used here is that of the declared
-- selected actual value coordinates, not a learned probe.

end Generic

section AffineTable

variable {I J K : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K]

def naturalHomogeneousTable (Z : I→J→ℝ) : Matrix (Option J) I ℝ :=
  fun j i=>match j with
  | none=>1
  | some j'=>Z i j'

def naturalHomogeneousState (z : J→ℝ) : Option J→ℝ :=
  fun j=>match j with | none=>1 | some j'=>z j'

theorem natural_homogeneous_column (Z : I→J→ℝ) (i : I) :
    (naturalHomogeneousTable Z).mulVec (Pi.single i 1)=naturalHomogeneousState (Z i) := by
  classical
  funext j
  simp [naturalHomogeneousTable,naturalHomogeneousState,Matrix.mulVec,dotProduct,Pi.single_apply]

/- Paper: Lemma 816 "Rank on natural prefixes" (Appendix G.1). -/
theorem natural_selected_minor_injective (D : Matrix (Option J) I ℝ)
    (rows : I→Option J) (hn : (D.submatrix rows id).det≠0) :
    Function.Injective D.mulVec := by
  have hi : Function.Injective (D.submatrix rows id).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  intro x y hxy
  apply hi
  funext i
  have hc := congrFun hxy (rows i)
  simpa [Matrix.mulVec,Matrix.submatrix,dotProduct] using hc

-- On the full homogeneous column space, the affine extension is
-- unique. Ambient extensions may differ off that space.

/- Paper: Lemma 816 "Rank on natural prefixes" (Appendix G.1). -/
theorem natural_table_reader_exists (Z : I→J→ℝ) (R : I→K→ℝ)
    (hi : Function.Injective (naturalHomogeneousTable Z).mulVec) :
    ∃ L : (Option J→ℝ)→ₗ[ℝ](K→ℝ),
      ∀ i,L (naturalHomogeneousState (Z i))=R i := by
  classical
  let D := Matrix.toLin' (naturalHomogeneousTable Z)
  let T := Matrix.toLin' (fun k i=>R i k : Matrix K I ℝ)
  have hD : Function.Injective D := hi
  have hk : LinearMap.ker D≤LinearMap.ker T := by
    rw [LinearMap.ker_eq_bot.mpr hD]
    exact bot_le
  obtain ⟨L,hL⟩ := (actual_linear_reader_iff D T).mpr hk
  refine ⟨L,?_⟩
  intro i
  have h := congrArg (fun A : (I→ℝ)→ₗ[ℝ](K→ℝ)=>A (Pi.single i 1)) hL
  change L ((naturalHomogeneousTable Z).mulVec (Pi.single i 1))=
    Matrix.mulVec (fun k i=>R i k : Matrix K I ℝ) (Pi.single i 1) at h
  rw [natural_homogeneous_column] at h
  exact h.trans (by funext k; simp [Matrix.mulVec,dotProduct,Pi.single_apply])

/- Paper: Lemma 816 "Rank on natural prefixes" (Appendix G.1). -/
theorem natural_table_reader_unique_on_span (Z : I→J→ℝ) (R : I→K→ℝ)
    (L M : (Option J→ℝ)→ₗ[ℝ](K→ℝ))
    (hL : ∀ i,L (naturalHomogeneousState (Z i))=R i)
    (hM : ∀ i,M (naturalHomogeneousState (Z i))=R i)
    (z : Option J→ℝ) (hz : z∈Submodule.span ℝ (Set.range (fun i=>naturalHomogeneousState (Z i)))) :
    L z=M z := by
  have hspan : Submodule.span ℝ (Set.range (fun i=>naturalHomogeneousState (Z i)))≤LinearMap.ker (L-M) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (naturalHomogeneousState (Z i))-M (naturalHomogeneousState (Z i))=0
    rw [hL,hM,sub_self]
  exact sub_eq_zero.mp (hspan hz)

theorem natural_affine_combination_homogeneous (Z : I→J→ℝ) (a : I→ℝ)
    (ha : ∑ i,a i=1) :
    naturalHomogeneousState (fun j=>∑ i,a i*Z i j)=
      ∑ i,a i • naturalHomogeneousState (Z i) := by
  funext j
  cases j with
  | none=>simpa [naturalHomogeneousState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ha.symm
  | some j=>simp [naturalHomogeneousState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/- Paper: Lemma 816 "Rank on natural prefixes" (Appendix G.1). -/
theorem natural_affine_table_lift (Z : I→J→ℝ) (R : I→K→ℝ)
    (rows : I→Option J) (hn : ((naturalHomogeneousTable Z).submatrix rows id).det≠0) :
    ∃ L : (Option J→ℝ)→ₗ[ℝ](K→ℝ),
      (∀ i,L (naturalHomogeneousState (Z i))=R i) ∧
      ∀ a : I→ℝ, (∑ i,a i=1)→
        L (naturalHomogeneousState (fun j=>∑ i,a i*Z i j))=∑ i,a i • R i := by
  obtain ⟨L,hL⟩ := natural_table_reader_exists Z R (natural_selected_minor_injective _ rows hn)
  refine ⟨L,hL,?_⟩
  intro a ha
  rw [natural_affine_combination_homogeneous Z a ha,map_sum]
  simp [map_smul,hL]

end AffineTable

end

end LTIntRelease.LTInt.P05

