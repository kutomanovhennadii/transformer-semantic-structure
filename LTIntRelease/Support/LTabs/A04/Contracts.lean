/- Shared formal support for the paper results.
In the paper: Section 1.4.
Related paper statements: Proposition 58, Theorem 59. -/
import LTIntRelease.Support.LTabs.A04.Complements

namespace LTIntRelease.LTabs.A04
open scoped BigOperators ENNReal
open MeasureTheory Set
noncomputable section

section Normalization
variable {I : Type*} [Fintype I] [DecidableEq I]

def jacobian (a : I → ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    a j • ((ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ) -
      ∑ k, a k • (ContinuousLinearMap.proj k : (I → ℝ) →L[ℝ] ℝ))

theorem jacobian_apply (a h : I → ℝ) (j : I) :
    jacobian a h j=rate Finset.univ a h j := by
  simp [jacobian,rate,avg,ContinuousLinearMap.sum_apply,smul_eq_mul]

theorem jacobian_entries (a : I → ℝ) (j k : I) :
    jacobian a (fun i => if i=k then 1 else 0) j =
      (if j=k then a j else 0)-a j*a k := by
  rw [jacobian_apply]
  simp [rate,avg,smul_eq_mul,Finset.sum_ite_eq',mul_sub,mul_ite]

def euclideanJacobian (a : I → ℝ) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
  (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2) (β := fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
    ((jacobian a).comp
      (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2) (β := fun _ : I => ℝ)).toContinuousLinearMap)

theorem euclideanJacobian_apply (a : I → ℝ) (h : EuclideanSpace ℝ I) :
    euclideanJacobian a h=euclideanRate a h := by
  ext j
  simp [euclideanJacobian,euclideanRate,jacobian_apply]
  rfl

theorem euclideanJacobian_bound (a : I → ℝ)
    (hI : (Finset.univ : Finset I).Nonempty) (ha : ProbRow Finset.univ a) :
    ‖euclideanJacobian a‖≤1/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro h
  rw [euclideanJacobian_apply]
  have H := euclideanRate_norm a h hI ha
  linarith

theorem jacobian_cross_bound (a h : I → ℝ) (ha : ProbRow Finset.univ a) :
    (∑ j,|jacobian a h j|)≤‖h‖ := by
  simp only [jacobian_apply]
  apply rate_cross Finset.univ a h ha ‖h‖ (norm_nonneg _)
  intro j hj
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm h j

end Normalization

section SharpFamily
variable {I : Type*} [DecidableEq I]

def nearSharpWeights (J : Finset I) (p q : I) (e : ℝ) : I → ℝ :=
  fun j => (if j=p then (1-e)/2 else 0)+(if j=q then (1-e)/2 else 0)+e/(J.card:ℝ)

theorem nearSharp_prob (J : Finset I) (p q : I) (hp : p∈J) (hq : q∈J)
    (e : ℝ) (he : 0<e) (he1 : e≤1) :
    ProbRow J (nearSharpWeights J p q e) ∧
      ∀ j∈J,0<nearSharpWeights J p q e j := by
  have hc : 0<(J.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p,hp⟩
  have hpos : ∀ j∈J,0<nearSharpWeights J p q e j := by
    intro j hj
    unfold nearSharpWeights
    have hA : 0≤(1-e)/2 := by linarith
    have hB : 0<e/(J.card:ℝ) := div_pos he hc
    split <;> split <;> linarith
  refine ⟨⟨fun j hj => (hpos j hj).le,?_⟩,hpos⟩
  unfold mass nearSharpWeights
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',hp,hq,if_true,
    Finset.sum_const,nsmul_eq_mul]
  field_simp [hc.ne']

theorem nearSharp_rate (J : Finset I) (p q : I) (hp : p∈J) (hq : q∈J)
    (hpq : p≠q) (e : ℝ) (j : I) :
    rate J (nearSharpWeights J p q e) (antisymmetric p q 1) j =
      ((1-e)/2+e/(J.card:ℝ))*antisymmetric p q 1 j := by
  apply antisymmetric_rate J p q hp hq hpq
  · simp [nearSharpWeights,hpq]
  · simp [nearSharpWeights,Ne.symm hpq]

theorem positive_rows_realizable (J : Finset I) (a : I → ℝ) (ha : ProbRow J a)
    (hp : ∀ j∈J,0<a j) (j : I) (hj : j∈J) :
    soft J (logits a) j=a j := by
  rw [soft_log J a hp j hj,weight,ha.2,div_one]

end SharpFamily

section MeasureContracts
variable {I Y Z F : Type*} [DecidableEq I]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem weighted_atom_mass (J : Finset I) (p : I → Y) (m : I → ℝ)
    (hm : ∀ j∈J,0 ≤ m j) :
    atomic J p m Set.univ=ENNReal.ofReal (mass J m) := by
  unfold atomic mass
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_sum_of_nonneg hm).symm

end MeasureContracts

/- `LTIntRelease.Literature.empiricalMeasure` is declared for an index type in `Type`,
   so the bridge to it is stated for `I : Type`. -/
section EmpiricalBridge
variable {I : Type} {Y : Type*} [DecidableEq I]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem uniform_atoms (J : Finset I) (p : I → Y) (hJ : J.Nonempty) :
    atomic J p (fun _ => (1:ℝ)/(J.card:ℝ))=LTIntRelease.Literature.empiricalMeasure J p := by
  unfold atomic LTIntRelease.Literature.empiricalMeasure LTIntRelease.Literature.diracSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [one_div,ENNReal.ofReal_inv_of_pos (by exact_mod_cast Finset.card_pos.mpr hJ),ENNReal.ofReal_natCast]

end EmpiricalBridge

section MeasureContracts
variable {I Y Z F : Type*} [DecidableEq I]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem weighted_pushforward (J : Finset I) (p : I → Y) (f : Y → Z)
    (hf : Measurable f) (w : Y → ℝ) (w' : Z → ℝ)
    (hw : ∀ j∈J,w (p j)=w' (f (p j))) :
    (atomic J p (weight J (fun j => w (p j)))).map f =
      atomic J (fun j => f (p j)) (weight J (fun j => w' (f (p j)))) := by
  rw [atomic_map J p _ f hf]
  unfold atomic
  have hd : mass J (fun j => w (p j))=mass J (fun j => w' (f (p j))) :=
    Finset.sum_congr rfl hw
  apply Finset.sum_congr rfl
  intro j hj
  rw [weight,weight,hw j hj,hd]

theorem normalized_restrict_uniform (H J : Finset I) (p : I → Y)
    (B : Set Y) (hB : MeasurableSet B)
    (hH : H.Nonempty) (hJ : J.Nonempty)
    [DecidablePred (fun j => p j∈B)]
    (hmask : H.filter (fun j => p j∈B)=J) :
    (atomic H p (fun _ => (1:ℝ)/(H.card:ℝ))).restrict B =
      ENNReal.ofReal ((J.card:ℝ)/(H.card:ℝ)) •
        atomic J p (fun _ => (1:ℝ)/(J.card:ℝ)) := by
  rw [atomic_restrict H p _ B hB,hmask]
  unfold atomic
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h : (J.card:ℝ)≠0 := by exact_mod_cast Finset.card_ne_zero.mpr hJ
  field_simp [h]

end MeasureContracts

section Heads
variable {H : Type*} [Fintype H]
variable {F : H → Type*} [∀ h, AddCommGroup (F h)] [∀ h, Module ℝ (F h)]
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/- Paper: Proposition 58 "Difference and differential of the projection" (Section 1.4). -/
theorem output_delta (O O' : ((h : H) → F h) →ₗ[ℝ] Y)
    (z z' : (h : H) → F h) (b b' : Y) :
    (O' z'+b')-(O z+b)=
      O (z'-z)+(O'-O) z+(O'-O) (z'-z)+(b'-b) :=
  affine_delta O O' z z' b b'

end Heads

section SharedBlocks
variable {H G : Type*} [Fintype H] [Fintype G] [DecidableEq H] [DecidableEq G]
variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/- Paper: Theorem 59 "Differential with respect to a shared parameter" (Section 1.4). -/
theorem shared_single_sum (g : H → G) (k : G) (v : P) :
    copySlots g (ContinuousLinearMap.single ℝ (fun _ : G => P) k v) =
      ∑ h ∈ Finset.univ.filter (fun h => g h=k),
        ContinuousLinearMap.single ℝ (fun _ : H => P) h v := by
  ext h
  simp [copySlots_apply,Finset.sum_apply,Finset.sum_filter,ContinuousLinearMap.single_apply,
    Finset.sum_ite_eq',eq_comm,Pi.single_apply]

/- Paper: Theorem 59 "Differential with respect to a shared parameter" (Section 1.4). -/
theorem shared_deriv_block (g : H → G) (L : (H → P) →L[ℝ] Y) (k : G) (v : P) :
    (L.comp (copySlots g)) (ContinuousLinearMap.single ℝ (fun _ : G => P) k v) =
      ∑ h ∈ Finset.univ.filter (fun h => g h=k),
        L (ContinuousLinearMap.single ℝ (fun _ : H => P) h v) := by
  rw [ContinuousLinearMap.comp_apply,shared_single_sum,map_sum]

end SharedBlocks
end
end LTIntRelease.LTabs.A04
