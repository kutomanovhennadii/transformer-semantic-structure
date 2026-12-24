/- Shared formal support for the paper results.
In the paper: Section 1.4.
Related paper statements: Theorem 56. -/
import LTIntRelease.Support.LTabs.A04.Modern
import LTIntRelease.Support.LTabs.A04.Measure
import LTIntRelease.Support.LTabs.A04.Witness

namespace LTIntRelease.LTabs.A04
open scoped BigOperators NNReal
open Set
noncomputable section
variable {I : Type*} [DecidableEq I]

section Smooth
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem avg_convexHull (J : Finset I) (a : I → ℝ) (v : I → F)
    (ha : ProbRow J a) :
    avg J a v ∈ convexHull ℝ (v '' (↑J : Set I)) := by
  exact (convex_convexHull ℝ _).sum_mem ha.1 ha.2
    (fun j hj => subset_convexHull ℝ _ ⟨j,hj,rfl⟩)

theorem kernel_contDiffOn (J : Finset I) (hJ : J.Nonempty)
    (w : I → E → ℝ) (v : I → E → F) (U : Set E)
    (hw : ∀ j ∈ J, ContDiffOn ℝ 1 (w j) U)
    (hv : ∀ j ∈ J, ContDiffOn ℝ 1 (v j) U)
    (hp : ∀ x ∈ U, ∀ j ∈ J, 0 < w j x) :
    ContDiffOn ℝ 1 (fun x => kernel J (fun j => w j x) (fun j => v j x)) U := by
  have hW : ContDiffOn ℝ 1 (fun x => mass J (fun j => w j x)) U := by
    unfold mass
    exact ContDiffOn.sum hw
  have hA : ∀ j ∈ J, ContDiffOn ℝ 1
      (fun x => weight J (fun k => w k x) j) U := by
    intro j hj
    exact (hw j hj).div hW (fun x hx => (mass_pos J hJ _ (hp x hx)).ne')
  unfold kernel avg
  exact ContDiffOn.sum (fun j hj => (hA j hj).smul (hv j hj))

theorem log_contDiffOn (J : Finset I) (w : I → E → ℝ) (U : Set E)
    (hw : ∀ j ∈ J, ContDiffOn ℝ 1 (w j) U)
    (hp : ∀ x ∈ U, ∀ j ∈ J, 0 < w j x) (j : I) (hj : j ∈ J) :
    ContDiffOn ℝ 1 (fun x => Real.log (w j x)) U :=
  (hw j hj).log (fun x hx => (hp x hx j hj).ne')

theorem kernel_fderiv_centered (J : Finset I) (hJ : J.Nonempty)
    (w : I → E → ℝ) (v : I → E → F)
    (dw : I → E →L[ℝ] ℝ) (dv : I → E →L[ℝ] F) (x h : E)
    (hp : ∀ j ∈ J, 0 < w j x)
    (hw : ∀ j ∈ J, HasFDerivAt (w j) (dw j) x)
    (hv : ∀ j ∈ J, HasFDerivAt (v j) (dv j) x) :
    let a := weight J (fun j => w j x)
    fderiv ℝ (fun y => kernel J (fun j => w j y) (fun j => v j y)) x h =
      avg J a (fun j => dv j h) +
      avg J a (fun j => (dw j h / w j x) • (v j x-kernel J (fun k => w k x) (fun k => v k x))) := by
  dsimp
  rw [(kernel_hasFDerivAt J hJ w v dw dv x hp hw hv).fderiv,outputCLM_centered]
  simp [kernel, div_eq_mul_inv, mul_comm]

theorem pairwise_diameter_exists (J : Finset I) (hJ : J.Nonempty) (v : I → F) :
    ∃ D : ℝ, DiameterBound J v D ∧ ∃ j ∈ J, ∃ k ∈ J, D=‖v j-v k‖ := by
  let S := (J ×ˢ J).image (fun p => ‖v p.1-v p.2‖)
  obtain ⟨j,hj⟩ := hJ
  have hS : S.Nonempty := ⟨0, by
    refine Finset.mem_image.mpr ⟨(j,j),?_,?_⟩
    · simp [hj]
    · simp⟩
  let D := S.max' hS
  have hp := Finset.max'_mem S hS
  obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp hp
  have hpq' : p∈J ∧ q∈J := Finset.mem_product.mp hpq
  refine ⟨D,⟨?_,?_⟩,p,hpq'.1,q,hpq'.2,he.symm⟩
  · change 0 ≤ S.max' hS
    rw [← he]; exact norm_nonneg _
  · intro a ha b hb
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)

theorem directional_sharp_bound (J : Finset I) (hJ : J.Nonempty)
    (u : I → E → ℝ) (du : I → E →L[ℝ] ℝ)
    (v : I → F) (x h : E)
    (hu : ∀ j ∈ J, HasFDerivAt (u j) (du j) x)
    (D : ℝ) (hD : DiameterBound J v D) :
    ‖fderiv ℝ (fun y => attend J (fun j => u j y) v) x h‖ ≤
      D * LTIntRelease.LTabs.A03.oscillation J hJ (fun j => du j h)/4 := by
  have hd := attend_hasFDerivAt J hJ u (fun j _ => v j) du (fun _ => 0) x hu
    (fun j hj => hasFDerivAt_const _ _)
  rw [hd.fderiv]
  simpa [outputCLM,avg,rateCLM_apply,ContinuousLinearMap.sum_apply] using
    sharp_rate_bound J hJ (soft J (fun j => u j x)) (fun j => du j h)
      (soft_prob J hJ _) v D hD

end Smooth

section Masks
variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem zero_weight_mass (J K : Finset I) (hJK : J ⊆ K)
    (w : I → ℝ) (hw : mass J w ≠ 0) :
    mass K (zeroWeight J w)=1 := by
  have h := extend_row J K hJK w (fun _ => (1:ℝ))
  simp only [avg, kernel, smul_eq_mul, mul_one] at h
  change (∑ x ∈ K, zeroWeight J w x) = 1
  rw [h]
  exact weight_mass J w hw

/- Paper: Theorem 56 "Finite difference of aggregates" (Section 1.4). -/
theorem union_rate_mass (J K : Finset I) (w z : I → ℝ)
    (hw : mass J w ≠ 0) (hz : mass K z ≠ 0) :
    mass (J∪K) (fun j => zeroWeight K z j-zeroWeight J w j)=0 := by
  change (∑ j ∈ J∪K, (zeroWeight K z j-zeroWeight J w j))=0
  rw [Finset.sum_sub_distrib,← mass,← mass,
    zero_weight_mass K _ Finset.subset_union_right z hz,
    zero_weight_mass J _ Finset.subset_union_left w hw,sub_self]

theorem kernel_extension_independent (J : Finset I) (w : I → ℝ)
    (v v' : I → F) (hv : ∀ j ∈ J,v j=v' j) :
    kernel J w v=kernel J w v' :=
  kernel_congr J w w v v' (fun _ _ => rfl) hv
end Masks

section Geometry
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact Euclidean statement, not the max norm of ordinary Pi. -/
def euclideanRate (a : I → ℝ) (h : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  (WithLp.equiv 2 _).symm (rate Finset.univ a (fun j => h j))

theorem euclideanRate_norm (a : I → ℝ) (h : EuclideanSpace ℝ I)
    (hI : (Finset.univ : Finset I).Nonempty) (ha : ProbRow Finset.univ a) :
    ‖euclideanRate a h‖≤‖h‖/2 := by
  have H := rate_euclidean_sq Finset.univ hI a (fun j => h j) ha
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only [euclideanRate,Real.norm_eq_abs,sq_abs]
  change Real.sqrt (∑ j, (rate Finset.univ a (fun j => h j) j)^2) ≤
    Real.sqrt (∑ j,(h j)^2)/2
  have hp : 0 ≤ ∑ j,(rate Finset.univ a (fun j => h j) j)^2 := by positivity
  have hq : 0 ≤ ∑ j,(h j)^2 := by positivity
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt hq,
    Real.sqrt_nonneg (∑ j,(rate Finset.univ a (fun j => h j) j)^2),
    Real.sqrt_nonneg (∑ j,(h j)^2)]

omit [Fintype I] in
theorem weighted_variance_tight (J : Finset I) (a h : I → ℝ)
    (ha : ProbRow J a) (hp : ∀ j ∈ J,0<a j)
    (l r : ℝ) (hlr : l≤r) (hh : ∀ j ∈ J,l≤h j ∧ h j≤r)
    (he : variance J a h=(r-l)^2/4) :
    avg J a h=(l+r)/2 ∧ ∀ j ∈ J,h j=l ∨ h j=r := by
  let c := (l+r)/2
  let b := fun j => a j*((r-l)^2/4-(h j-c)^2)
  have hb : ∀ j ∈ J,0≤b j := by
    intro j hj
    apply mul_nonneg (ha.1 j hj)
    dsimp [c]
    have H := hh j hj
    nlinarith [mul_nonneg (sub_nonneg.mpr H.1) (sub_nonneg.mpr H.2)]
  have hsum : (∑ j ∈ J,b j)= -(avg J a h-c)^2 := by
    have H := variance_center J a h ha c
    rw [he] at H
    unfold b
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      show (∑ i ∈ J, a i) = 1 from ha.2,one_mul]
    linarith
  have hn := Finset.sum_nonneg hb
  have hz : avg J a h-c=0 := by nlinarith [sq_nonneg (avg J a h-c)]
  refine ⟨sub_eq_zero.mp hz,?_⟩
  have hs : (∑ j ∈ J,b j)=0 := by rw [hsum,hz]; ring
  intro j hj
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hs j hj
  have H : (r-l)^2/4-(h j-c)^2=0 :=
    (mul_eq_zero.mp hj0).resolve_left (hp j hj).ne'
  have H' : (h j-l)*(h j-r)=0 := by dsimp [c] at H; nlinarith
  rcases mul_eq_zero.mp H' with h'|h'
  · exact Or.inl (sub_eq_zero.mp h')
  · exact Or.inr (sub_eq_zero.mp h')

end Geometry

section LocalBlock
open LTIntRelease.LTabs.A01
variable {n : ℕ} {E F : Fin n → Type*}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

def positionCoefficient (J : Finset (Fin n)) (i : Fin n)
    (a c LQ LK LV : Fin n → ℝ) (k : Fin n) : ℝ :=
  (if k=i then ∑ j ∈ J,a j*c j*LQ j else 0)+
    (if k∈J then a k*(LV k+c k*LK k) else 0)

theorem positionCoefficient_future (J : Finset (Fin n)) (i k : Fin n)
    (hJ : ∀ j ∈ J,j ≤ i) (hk : i<k) (a c LQ LK LV : Fin n → ℝ) :
    positionCoefficient J i a c LQ LK LV k=0 := by
  have hki : k≠i := ne_of_gt hk
  have hkJ : k∉J := fun h => not_lt_of_ge (hJ k h) hk
  simp [positionCoefficient,hki,hkJ]

theorem local_block_bound (J : Finset (Fin n)) (i k : Fin n)
    (T : State E →L[ℝ] State F) (a c LQ LK LV : Fin n → ℝ)
    (hM : 0≤positionCoefficient J i a c LQ LK LV k)
    (h : ∀ x : State E, ‖T x i‖ ≤
      (∑ j ∈ J,a j*c j*LQ j)*‖x i‖+
        ∑ j ∈ J,a j*(LV j+c j*LK j)*‖x j‖) :
    blockNormMatrix T i k ≤ positionCoefficient J i a c LQ LK LV k := by
  unfold blockNormMatrix
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro v
  have H := h (injectCoord k v)
  have hinj : ∀ j, ‖injectCoord k v j‖ = if j=k then ‖v‖ else 0 := by
    intro j
    by_cases hj : j=k
    · subst j; simp [injectCoord]
    · simp [injectCoord,hj]
  simp only [hinj] at H
  change ‖T (injectCoord k v) i‖ ≤ _
  refine H.trans_eq ?_
  unfold positionCoefficient
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
  by_cases hi : k=i <;> by_cases hj : k∈J <;> simp [hi,hj,add_mul] <;> ring

theorem max_to_two (T : State E →L[ℝ] State F) (L : ℝ)
    (hL : 0≤L) (h : ∀ x, maxPos (T x)≤L*maxPos x) (x : State E) :
    twoPos (T x)≤Real.sqrt (n:ℝ)*L*twoPos x := by
  calc
    _ ≤ Real.sqrt (n:ℝ)*maxPos (T x) := two_le_sqrt_n_max _
    _ ≤ Real.sqrt (n:ℝ)*(L*maxPos x) := mul_le_mul_of_nonneg_left (h x) (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (max_le_two x) (by positivity)

theorem two_to_max (T : State E →L[ℝ] State F) (L : ℝ)
    (hL : 0≤L) (h : ∀ x, twoPos (T x)≤L*twoPos x) (x : State E) :
    maxPos (T x)≤Real.sqrt (n:ℝ)*L*maxPos x := by
  calc
    _ ≤ twoPos (T x) := max_le_two _
    _ ≤ L*twoPos x := h x
    _ ≤ L*(Real.sqrt (n:ℝ)*maxPos x) := mul_le_mul_of_nonneg_left (two_le_sqrt_n_max x) hL
    _ = _ := by ring
end LocalBlock

section Witnesses

def causalScalarHead (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  attend (Finset.univ.filter (fun j => j ≤ i)) (fun j => x i*x j) x

theorem causalScalar_second (M t : ℝ) :
    causalScalarHead (fun j => if j=0 then M else t) 1=scalarRow M t := by
  rw [scalarRow_attention]
  unfold causalScalarHead
  have hJ : (Finset.univ.filter (fun j : Fin 2 => j≤1))=Finset.univ := by
    ext j; fin_cases j <;> decide
  rw [hJ]
  unfold attend
  apply avg_congr
  · intro j hj; fin_cases j <;> simp [mul_comm]
  · intros; rfl

theorem causalScalar_not_lipschitz :
    ¬ ∃ L : ℝ≥0,LipschitzWith L causalScalarHead := by
  rintro ⟨L,hL⟩
  apply no_uniform_slice_lipschitz
  refine ⟨L,?_⟩
  intro M
  have hi : LipschitzWith 1 (fun t : ℝ => (fun j : Fin 2 => if j=0 then M else t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    rw [dist_pi_le_iff (dist_nonneg)]
    intro j
    fin_cases j <;> simp [dist_nonneg]
  have hp : LipschitzWith 1 (fun z : Fin 2 → ℝ => z 1) := by
    exact LipschitzWith.of_dist_le_mul (fun x y => by
      simpa using dist_le_pi_dist x y (1:Fin 2))
  have H := hp.comp (hL.comp hi)
  simpa [Function.comp_def,causalScalar_second] using H

end Witnesses
end
end LTIntRelease.LTabs.A04
