/- Formation and reuse of semantic structures.
In the paper: Section 6.9.
Related paper statements: Proposition 669. -/
import Mathlib

namespace LTIntRelease.LTInt.P05

open Set Filter Metric

open scoped Topology RealInnerProductSpace NNReal

noncomputable section

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/- The functional displacement subtracted from the physical state by the deletion intervention. -/

def lineShift (b f : B) (t : ℝ) := ((1-t) * ⟪f,b⟫) • f

theorem lineShift_realize (b v : B) (h : ⟪v,b⟫ ≠ 0) :
    ∃ f : B, ‖f‖ = 1 ∧ lineShift b f (1 - ‖v‖^2 / ⟪v,b⟫) = v := by
  have hv : v ≠ 0 := fun e => h (by rw [e, inner_zero_left])
  have hn := norm_ne_zero_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, Real.norm_eq_abs, hn], ?_⟩
  rw [lineShift,real_inner_smul_left, smul_smul]
  convert one_smul ℝ v using 2
  field_simp
  ring

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
theorem lineShift_diameter (b v : B) :
    ‖v - (2:ℝ)⁻¹ • b‖ ^ 2 = ‖v‖^2 - ⟪v,b⟫ + (‖b‖/2)^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  ring

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
theorem deletion_sphere [FiniteDimensional ℝ B] (b v : B) :
    (∃ U : Submodule ℝ B, (U.orthogonalProjection b : B) = v) ↔
      ‖v - (2:ℝ)⁻¹ • b‖ = ‖b‖/2 := by
  have iff : ‖v - (2:ℝ)⁻¹ • b‖ = ‖b‖/2 ↔ ⟪v,b⟫ = ‖v‖^2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), lineShift_diameter]
    constructor <;> intro h <;> linarith
  rw [iff]
  constructor
  · rintro ⟨U, rfl⟩
    have e := U.orthogonalProjection_inner_eq_zero b _ (U.orthogonalProjection b).property
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at e
    exact sub_eq_zero.mp e
  · intro h
    refine ⟨Submodule.span ℝ {v}, Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
      (Submodule.subset_span (Set.mem_singleton v)) ?_⟩
    intro w hw
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm,h,sub_self,mul_zero]

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
theorem attenuation_ball (b v : B) (hb : b ≠ 0) :
    (∃ f : B, ‖f‖ = 1 ∧ ∃ t ∈ Icc (0:ℝ) 1, lineShift b f t = v) ↔
      ‖v - (2:ℝ)⁻¹ • b‖ ≤ ‖b‖/2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), lineShift_diameter]
  constructor
  · rintro ⟨f,hf,t,⟨h0,h1⟩,rfl⟩
    rw [lineShift,real_inner_smul_left,norm_smul,hf,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg ⟪f,b⟫)]
  · intro h
    by_cases hv : v = 0
    · have hn := norm_ne_zero_iff.mpr hb
      exact ⟨‖b‖⁻¹ • b, by simp [norm_smul,Real.norm_eq_abs,hn],1,right_mem_Icc.mpr
        zero_le_one,by simp [lineShift,hv]⟩
    have hp : 0 < ⟪v,b⟫ := by nlinarith [norm_pos_iff.mpr hv]
    obtain ⟨f,hf,e⟩ := lineShift_realize b v hp.ne'
    exact ⟨f,hf,_,⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith)),
      sub_le_self _ (by positivity)⟩,e⟩

/- Paper: Proposition 669 "Detection of dependence" (Section 6.9). -/
theorem lineShift_dense (b : B) (hb : b ≠ 0) :
    Dense {v | ∃ f : B, ‖f‖ = 1 ∧ ∃ t, lineShift b f t = v} := by
  intro v
  by_cases h : ⟪v,b⟫ = 0
  · have ht : Tendsto (fun t : ℝ => v + t • b) (𝓝[≠] 0) (𝓝 v) := by
      simpa using ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => v + t • b)).continuousWithinAt
          (s := {0}ᶜ) (x := 0)).tendsto
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn : ⟪v + t • b,b⟫ ≠ 0 := by
      rw [inner_add_left,h,zero_add,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact mul_ne_zero (show t ≠ 0 from ht') (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))
    obtain ⟨f,hf,e⟩ := lineShift_realize _ _ hn
    exact ⟨f,hf,_,e⟩
  · obtain ⟨f,hf,e⟩ := lineShift_realize _ _ h
    exact subset_closure ⟨f,hf,_,e⟩

theorem lineShift_detect {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [T2Space Y] (b : B) (hb : b ≠ 0)
    (J : B →L[ℝ] E) (z : E) (R : E → Y)
    (hc : ContinuousOn R (Set.range (fun v => z - J v))) :
    (∀ f : B, ‖f‖ = 1 → ∀ t, R (z - J (lineShift b f t)) = R z) ↔
      ∀ v, R (z - J v) = R z := by
  refine ⟨fun h v => ?_, fun h f _ t => h _⟩
  have H : Continuous (fun u => R (z - J u)) :=
    hc.comp_continuous (continuous_const.sub J.continuous) (fun u => ⟨u,rfl⟩)
  have sub : {u | ∃ f : B, ‖f‖ = 1 ∧ ∃ t, lineShift b f t = u} ⊆
      {u | R (z - J u) = R z} := by
    rintro _ ⟨f,hf,t,rfl⟩
    exact h f hf t
  exact closure_minimal sub (isClosed_eq H continuous_const) (lineShift_dense b hb v)

end

end LTIntRelease.LTInt.P05

