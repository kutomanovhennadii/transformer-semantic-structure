/- Shared formal support for the paper results.
In the paper: Section 1.2.
Related paper statements: Proposition 16. -/
import LTIntRelease.Support.LTabs.A04.Core
import LTIntRelease.Support.Literature.Measures

namespace LTIntRelease.LTabs.A04
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

variable {I Y Z F : Type*} [DecidableEq I]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
/-- The measure is supported on the declared, position-labelled atoms.
    Nonnegative real masses are converted to ENNReal before constructing it. -/
def atomic (J : Finset I) (p : I → Y) (a : I → ℝ) : Measure Y :=
  ∑ j ∈ J, ENNReal.ofReal (a j) • Measure.dirac (p j)

theorem atomic_integrable (J : Finset I) (p : I → Y) (a : I → ℝ)
    (v : Y → F) : Integrable v (atomic J p a) := by
  induction J using Finset.induction_on with
  | empty => simp [atomic]
  | @insert j J hj ih =>
    have hd : Integrable v (Measure.dirac (p j)) := integrable_dirac
    have hs : Integrable v (ENNReal.ofReal (a j) • Measure.dirac (p j)) :=
      hd.smul_measure (by simp)
    rw [atomic,Finset.sum_insert hj]
    exact hs.add_measure ih

/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
theorem atomic_integral (J : Finset I) (p : I → Y) (a : I → ℝ)
    (ha : ∀ j ∈ J,0 ≤ a j) (v : Y → F) :
    (∫ y, v y ∂atomic J p a)=avg J a (fun j => v (p j)) := by
  induction J using Finset.induction_on with
  | empty => simp [atomic,avg]
  | @insert j J hj ih =>
    have hd : Integrable v (Measure.dirac (p j)) := integrable_dirac
    have hs : Integrable v (ENNReal.ofReal (a j) • Measure.dirac (p j)) :=
      hd.smul_measure (by simp)
    have haJ : ∀ k ∈ J,0≤a k := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have hsplit : atomic (insert j J) p a =
        ENNReal.ofReal (a j) • Measure.dirac (p j) + atomic J p a := by
      simp only [atomic, Finset.sum_insert hj]
    rw [hsplit,integral_add_measure hs (atomic_integrable J p a v),
      integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (ha j (Finset.mem_insert_self _ _)),
      ih haJ]
    simp [avg,Finset.sum_insert hj]

theorem atomic_univ (J : Finset I) (p : I → Y) (a : I → ℝ)
    (ha : ProbRow J a) : atomic J p a Set.univ = 1 := by
  have h : atomic J p a Set.univ = ∑ j ∈ J, ENNReal.ofReal (a j) := by
    unfold atomic
    rw [Measure.finset_sum_apply]
    simp [Measure.smul_apply]
  rw [h,← ENNReal.ofReal_sum_of_nonneg (fun j hj => ha.1 j hj),← mass,ha.2]
  simp

/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
theorem atomic_singleton (J : Finset I) (p : I → Y) (a : I → ℝ)
    (hp : Function.Injective p) (j : I) (hj : j ∈ J) :
    atomic J p a {p j}=ENNReal.ofReal (a j) := by
  classical
  unfold atomic
  rw [Measure.finset_sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [Measure.smul_apply]
  · intro k hk hkj
    have hne : p k ≠ p j := fun h => hkj (hp h)
    simp [Measure.smul_apply,Measure.dirac_apply,hne]
  · intro hn
    exact False.elim (hn hj)

theorem atomic_map (J : Finset I) (p : I → Y) (a : I → ℝ)
    (f : Y → Z) (hf : Measurable f) :
    (atomic J p a).map f=atomic J (fun j => f (p j)) a := by
  induction J using Finset.induction_on with
  | empty => simp [atomic]
  | @insert j J hj ih =>
    simp only [atomic,Finset.sum_insert hj] at *
    rw [Measure.map_add _ _ hf,Measure.map_smul,Measure.map_dirac hf,ih]

theorem atomic_restrict (J : Finset I) (p : I → Y) (a : I → ℝ)
    (B : Set Y) (hB : MeasurableSet B) [DecidablePred (fun j => p j ∈ B)] :
    (atomic J p a).restrict B=atomic (J.filter (fun j => p j ∈ B)) p a := by
  ext C hC
  rw [Measure.restrict_apply hC]
  unfold atomic
  rw [Measure.finset_sum_apply _ _ (C ∩ B),Measure.finset_sum_apply _ _ C,
      Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : p j ∈ B
  · classical
    simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator_apply,Set.mem_inter_iff,h]
  · simp [Measure.smul_apply,Measure.dirac_apply,h]

/- Paper: Proposition 16 "Measure representation" (Section 1.2). -/
theorem normalized_atom_integral (J : Finset I) (hJ : J.Nonempty)
    (p : I → Y) (w : I → ℝ) (hw : ∀ j ∈ J,0<w j)
    (v : Y → F) :
    (∫ y, v y ∂atomic J p (weight J w))=kernel J w (fun j => v (p j)) :=
  atomic_integral J p _ (weight_prob J hJ w hw).1 v

theorem nonuniform_normalization (J : Finset I) (m w : I → ℝ) (v : I → F) :
    kernel J (fun j => m j*w j) v =
      (mass J (fun j => m j*w j))⁻¹ •
        (∑ j ∈ J,(m j*w j) • v j) := by
  unfold kernel avg weight
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul]
  congr 1
  ring

theorem finite_push_kernel (J : Finset I) (p : I → Y) (f : Y → Z)
    (hf : Measurable f) (w : Y → ℝ) (w' : Z → ℝ) (v : Y → F) (v' : Z → F)
    (hw : ∀ j ∈ J,w (p j)=w' (f (p j)))
    (hv : ∀ j ∈ J,v (p j)=v' (f (p j))) :
    kernel J (fun j => w (p j)) (fun j => v (p j)) =
      kernel J (fun j => w' (f (p j))) (fun j => v' (f (p j))) :=
  kernel_congr J _ _ _ _ hw hv

/-- The conditional mask is the full inverse image on the original support. -/
theorem map_restrict_compatible (μ : Measure Y) (f : Y → Z) (hf : Measurable f)
    (B : Set Z) (hB : MeasurableSet B) :
    (μ.restrict (f ⁻¹' B)).map f=(μ.map f).restrict B := by
  ext C hC
  rw [Measure.map_apply hf hC,Measure.restrict_apply (hf hC),
    Measure.restrict_apply hC,Measure.map_apply hf (hC.inter hB)]
  rfl

theorem marked_injective {A : Type*} (x : I → A) :
    Function.Injective (fun i => (i,x i)) := fun i j h => congrArg Prod.fst h

/-- Finite histories with positive atom masses. The singleton event retains the
    index even when feature values are repeated. -/
theorem marked_history_recover {A : Type*}
    [MeasurableSpace (I × A)] [MeasurableSingletonClass (I × A)]
    (J : Finset I) (a : I → ℝ) (x y : I → A) (ha : ∀ j ∈ J,0<a j)
    (he : atomic J (fun j => (j,x j)) a=atomic J (fun j => (j,y j)) a) :
    ∀ j ∈ J,x j=y j := by
  classical
  intro j hj
  by_contra hne
  have hx := atomic_singleton J (fun i => (i,x i)) a (marked_injective x) j hj
  have hy : atomic J (fun i => (i,y i)) a {(j,x j)}=0 := by
    unfold atomic
    rw [Measure.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have H : (k,y k) ≠ (j,x j) := by
      intro h
      have hh : k = j := congrArg Prod.fst h
      subst k
      exact hne (congrArg Prod.snd h).symm
    simp [Measure.smul_apply,Measure.dirac_apply,H]
  rw [he,hy] at hx
  exact (ENNReal.ofReal_pos.mpr (ha j hj)).ne' hx.symm

end
end LTIntRelease.LTabs.A04
