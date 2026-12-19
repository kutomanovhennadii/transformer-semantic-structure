/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A04.Density

namespace LTIntRelease.LTabs.A04
open scoped BigOperators ENNReal Topology
open MeasureTheory Set
noncomputable section
section FiniteMeasures
variable {I Y Z F : Type*} [DecidableEq I]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem atomic_potential_ratio (J : Finset I) (p : I → Y) (m : I → ℝ)
    (hm : ∀ j ∈ J,0 ≤ m j) (w : Y → ℝ) (v : Y → F) :
    (∫ y, w y ∂atomic J p m)⁻¹ •
      (∫ y, w y • v y ∂atomic J p m) =
        kernel J (fun j => m j*w (p j)) (fun j => v (p j)) := by
  rw [atomic_integral J p m hm w,
    atomic_integral J p m hm (fun y => w y • v y),
    nonuniform_normalization]
  unfold avg mass
  simp only [smul_eq_mul,smul_smul]

theorem uniform_kernel_ratio (J : Finset I) (hJ : J.Nonempty)
    (p : I → Y) (w : Y → ℝ) (hw : ∀ j ∈ J,0<w (p j)) (v : Y → F) :
    (∫ y, w y ∂atomic J p (fun _ => (J.card:ℝ)⁻¹))⁻¹ •
      (∫ y, w y • v y ∂atomic J p (fun _ => (J.card:ℝ)⁻¹)) =
        kernel J (fun j => w (p j)) (fun j => v (p j)) := by
  rw [atomic_potential_ratio J p _ (fun j hj => by positivity)]
  unfold kernel
  apply avg_congr
  · intro j hj
    exact weight_scale J (fun j => w (p j)) (J.card:ℝ)⁻¹
      (by positivity) (mass_pos J hJ _ hw).ne' j
  · intro j hj; rfl


end FiniteMeasures

section Local
variable {I F : Type*} [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pairwise_value_local (J : Finset I) (a : I → ℝ) (ha : ProbRow J a)
    (v dv : I → F) (h d LV LI LK LQ : I → ℝ) (q : ℝ)
    (hd : ∀ j ∈ J,0≤d j) (hq : 0≤q)
    (hV : ∀ j ∈ J,0≤LV j) (hI : ∀ j ∈ J,0≤LI j)
    (hK : ∀ j ∈ J,0≤LK j) (hQ : ∀ j ∈ J,0≤LQ j)
    (hv : ∀ j ∈ J,‖dv j‖≤LV j*d j+LI j*q)
    (hh : ∀ j ∈ J,|h j|≤LQ j*q+LK j*d j) :
    ‖avg J a dv+avg J a (fun j => h j • (v j-avg J a v))‖ ≤
      (∑ j ∈ J,a j*(LI j+‖v j-avg J a v‖*LQ j))*q+
        ∑ j ∈ J,a j*(LV j+‖v j-avg J a v‖*LK j)*d j := by
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_avg_le J a dv ha.1
  have h2 := norm_avg_le J a (fun j => h j • (v j-avg J a v)) ha.1
  have h3 : (∑ j ∈ J,a j*‖dv j‖)≤∑ j ∈ J,a j*(LV j*d j+LI j*q) :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hv j hj) (ha.1 j hj))
  have h4 : (∑ j ∈ J,a j*‖h j • (v j-avg J a v)‖)≤
      ∑ j ∈ J,a j*((LQ j*q+LK j*d j)*‖v j-avg J a v‖) := by
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hh j hj) (norm_nonneg _)) (ha.1 j hj)
  have he : (∑ j ∈ J,a j*(LV j*d j+LI j*q))+
      (∑ j ∈ J,a j*((LQ j*q+LK j*d j)*‖v j-avg J a v‖)) =
      (∑ j ∈ J,a j*(LI j+‖v j-avg J a v‖*LQ j))*q+
        ∑ j ∈ J,a j*(LV j+‖v j-avg J a v‖*LK j)*d j := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  linarith
end Local

section Smooth
variable {I : Type*} [DecidableEq I]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exact_differential_direction (J : Finset I) (hJ : J.Nonempty)
    (u : I → E → ℝ) (v : I → E → F) (du : I → E →L[ℝ] ℝ)
    (dv : I → E →L[ℝ] F) (x h : E)
    (hu : ∀ j∈J,HasFDerivAt (u j) (du j) x)
    (hv : ∀ j∈J,HasFDerivAt (v j) (dv j) x) :
    fderiv ℝ (fun y=>attend J (fun j=>u j y) (fun j=>v j y)) x h =
      avg J (soft J (fun j=>u j x)) (fun j=>dv j h)+
      avg J (soft J (fun j=>u j x))
        (fun j=>du j h • (v j x-avg J (soft J (fun k=>u k x)) (fun k=>v k x))) := by
  rw [(attend_hasFDerivAt J hJ u v du dv x hu hv).fderiv,outputCLM_centered]
end Smooth

section Positional
open LTIntRelease.LTabs.A01
variable {n : ℕ} {E F : Fin n → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i,NormedSpace ℝ (F i)]

theorem row_majorant_to_blocks (T : State E →L[ℝ] State F)
    (M : Fin n → Fin n → ℝ) (hm : ∀ i j,0≤M i j)
    (h : ∀ x i,‖T x i‖≤∑ j:Fin n,M i j*‖x j‖) :
    ∀ i j, blockNormMatrix T i j≤M i j := by
  intro i j
  change ‖block T i j‖≤M i j
  apply ContinuousLinearMap.opNorm_le_bound _ (hm i j)
  intro x
  have H := h (injectCoord j x) i
  change ‖T (injectCoord j x) i‖≤_ at H
  have Hsum : (∑ k:Fin n,M i k*‖(injectCoord j x) k‖)=M i j*‖x‖ := by
    classical
    rw [Finset.sum_eq_single j]
    · simp [injectCoord]
    · intro k hk hkj; simp [injectCoord,hkj,Ne.symm hkj]
    · simp
  rw [Hsum] at H
  exact H
end Positional

section Euclidean
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- On a finite-dimensional support the operator norm is attained on the sphere
    when the support is nonempty. Equality forces exactly two balanced entries. -/
theorem euclideanJacobian_opNorm_eq (a : I → ℝ) [Nonempty I]
    (ha : ProbRow (Finset.univ : Finset I) a)
    (hp : ∀ j,0<a j)
    (he : ‖euclideanJacobian a‖=1/2) :
    ∃ p q : I, p≠q ∧ (Finset.univ : Finset I)={p,q} ∧ a p=1/2 ∧ a q=1/2 := by
  let L := euclideanJacobian a
  have hne : (Metric.sphere (0:EuclideanSpace ℝ I) 1).Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty I›
    refine ⟨EuclideanSpace.single j 1,?_⟩
    simp [Metric.mem_sphere,dist_zero_right]
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0:EuclideanSpace ℝ I) 1).exists_isMaxOn
    hne (L.continuous.norm.continuousOn)
  have hxn : ‖x‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx
  have hnorm : ‖L‖≤‖L x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    by_cases hy:y=0
    · simp [hy]
    have hypos : 0<‖y‖ := norm_pos_iff.mpr hy
    let z := ‖y‖⁻¹ • y
    have hz : z∈Metric.sphere (0:EuclideanSpace ℝ I) 1 := by
      simp [z,Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hypos.le),hypos.ne']
    have h := hmax hz
    have hyz : y=‖y‖ • z := by simp [z,smul_smul,hypos.ne']
    calc
      ‖L y‖ = ‖y‖*‖L z‖ := by
        conv_lhs => rw [hyz]
        rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y)]
      _ ≤ ‖L x‖*‖y‖ := by rw [mul_comm ‖L x‖]; gcongr; exact h
  have hLx : ‖L x‖=1/2 := by
    have H := euclideanRate_norm a x Finset.univ_nonempty ha
    rw [← euclideanJacobian_apply] at H
    change ‖L x‖≤‖x‖/2 at H
    rw [he] at hnorm
    rw [hxn] at H
    exact le_antisymm (by norm_num at H ⊢; exact H) hnorm
  have hsum : (∑ j : I,(x j)^2)=1 := by
    rw [EuclideanSpace.norm_eq] at hxn
    simp only [Real.norm_eq_abs,sq_abs] at hxn
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun j _=>sq_nonneg (x j)))]
  have hsum' : (∑ j : I,(rate Finset.univ a (fun k=>x k) j)^2)=1/4 := by
    rw [EuclideanSpace.norm_eq] at hLx
    simp only [L,euclideanJacobian_apply,euclideanRate,Real.norm_eq_abs,sq_abs,
      WithLp.equiv_symm_pi_apply] at hLx
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
      (fun j _=>sq_nonneg (rate Finset.univ a (fun k=>x k) j)))]
  obtain ⟨p,q,hpq,hJ,hp',hq',_,_⟩ := rate_equality_two
    (Finset.univ : Finset I) Finset.univ_nonempty a (fun j=>x j) ha
    (fun j hj=>hp j) (by rw [hsum]; norm_num) (by rw [hsum,hsum'])
  exact ⟨p,q,hpq,hJ,hp',hq'⟩


theorem euclideanJacobian_opNorm_converse (a : I → ℝ) [Nonempty I]
    (ha : ProbRow (Finset.univ : Finset I) a)
    (p q : I) (hpq : p≠q) (hJ : (Finset.univ : Finset I)={p,q})
    (hap : a p=1/2) (haq : a q=1/2) :
    ‖euclideanJacobian a‖=1/2 := by
  apply le_antisymm (euclideanJacobian_bound a Finset.univ_nonempty ha)
  let x : EuclideanSpace ℝ I := (WithLp.equiv 2 _).symm (antisymmetric p q 1)
  have hxn : 0<‖x‖ := by
    apply norm_pos_iff.mpr
    intro H
    have H' := congrArg (fun v : EuclideanSpace ℝ I => v p) H
    simp [x,antisymmetric] at H'
  have hx : euclideanJacobian a x=(1/2:ℝ) • x := by
    rw [euclideanJacobian_apply]
    ext j
    change rate Finset.univ a (antisymmetric p q 1) j=(1/2:ℝ)*antisymmetric p q 1 j
    exact antisymmetric_rate Finset.univ p q (Finset.mem_univ _) (Finset.mem_univ _) hpq a _ _ hap haq j
  have H := (euclideanJacobian a).le_opNorm x
  rw [hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at H
  exact le_of_mul_le_mul_right H hxn
end Euclidean

section History
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]

theorem unmarked_swap (a b : A) :
    atomic (Finset.univ : Finset (Fin 2)) (fun j => if j=0 then a else b) (fun _ => (1:ℝ)/2) =
      atomic (Finset.univ : Finset (Fin 2)) (fun j => if j=0 then b else a) (fun _ => (1:ℝ)/2) := by
  simp [atomic,Fin.sum_univ_two,add_comm]
end History

end
end LTIntRelease.LTabs.A04
