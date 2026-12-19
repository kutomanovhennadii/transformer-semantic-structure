/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A10.Joint
import LTIntRelease.Support.VarianceScaling
import LTIntRelease.Support.LTabs.A01.Transfer

namespace LTIntRelease.LTabs.A10
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open Classical
open LTIntRelease.VarianceScaling
noncomputable section

section Scalar
variable {Ω I J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ]

theorem cov_add_left {X Y Z : Ω → ℝ}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    cov μ (X + Y) Z = cov μ X Z + cov μ Y Z := by
  unfold cov VarianceScaling.center
  rw [integral_add' (hx.integrable one_le_two) (hy.integrable one_le_two)]
  have he : (fun w => ((X + Y) w - ((∫ a, X a ∂μ) + ∫ a, Y a ∂μ)) *
      (Z w - ∫ a, Z a ∂μ)) =
      fun w => (X w - ∫ a, X a ∂μ) * (Z w - ∫ a, Z a ∂μ) +
        (Y w - ∫ a, Y a ∂μ) * (Z w - ∫ a, Z a ∂μ) := by
    funext w
    simp only [Pi.add_apply]
    ring
  rw [he]
  exact integral_add (cov_integrable μ hx hz) (cov_integrable μ hy hz)

theorem cov_add_right {X Y Z : Ω → ℝ}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    cov μ X (Y + Z) = cov μ X Y + cov μ X Z := by
  rw [cov_symm μ X (Y+Z), cov_add_left μ hy hz hx,
    cov_symm μ Y X, cov_symm μ Z X]

theorem cov_sum_left (s : Finset I) (X : I → Ω → ℝ) (Y : Ω → ℝ)
    (hx : ∀ i ∈ s, MemLp (X i) 2 μ) (hy : MemLp Y 2 μ) :
    cov μ (∑ i ∈ s, X i) Y = ∑ i ∈ s, cov μ (X i) Y := by
  unfold cov
  simp_rw [center_sum μ s X hx, Finset.sum_mul]
  exact integral_finset_sum s (fun i hi => cov_integrable μ (hx i hi) hy)

theorem cov_sum_right (s : Finset J) (X : Ω → ℝ) (Y : J → Ω → ℝ)
    (hx : MemLp X 2 μ) (hy : ∀ j ∈ s, MemLp (Y j) 2 μ) :
    cov μ X (∑ j ∈ s, Y j) = ∑ j ∈ s, cov μ X (Y j) := by
  rw [cov_symm μ X _, cov_sum_left μ s Y X hy hx]
  apply Finset.sum_congr rfl
  intro j hj
  exact cov_symm μ (Y j) X

theorem cov_two_sums (s : Finset I) (t : Finset J)
    (X : I → Ω → ℝ) (Y : J → Ω → ℝ)
    (hx : ∀ i ∈ s, MemLp (X i) 2 μ) (hy : ∀ j ∈ t, MemLp (Y j) 2 μ) :
    cov μ (∑ i ∈ s, X i) (∑ j ∈ t, Y j) =
      ∑ i ∈ s, ∑ j ∈ t, cov μ (X i) (Y j) := by
  rw [cov_sum_left μ s X _ hx (memLp_finset_sum' t hy)]
  apply Finset.sum_congr rfl
  intro i hi
  exact cov_sum_right μ t (X i) Y (hx i hi) hy

theorem cov_weighted_sums (s : Finset I) (t : Finset J)
    (a : I → ℝ) (b : J → ℝ) (X : I → Ω → ℝ) (Y : J → Ω → ℝ)
    (hx : ∀ i ∈ s, MemLp (X i) 2 μ) (hy : ∀ j ∈ t, MemLp (Y j) 2 μ) :
    cov μ (∑ i ∈ s, fun w => a i * X i w)
      (∑ j ∈ t, fun w => b j * Y j w) =
        ∑ i ∈ s, ∑ j ∈ t, a i * b j * cov μ (X i) (Y j) := by
  rw [cov_two_sums μ s t _ _ (fun i hi => (hx i hi).const_mul _)
    (fun j hj => (hy j hj).const_mul _)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact cov_scale μ _ _ _ _

end Scalar

section Matrix
variable {Ω I J K L : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ]

def crossCov (X : Ω → I → ℝ) (Y : Ω → J → ℝ) : Matrix I J ℝ :=
  fun i j => cov μ (fun w => X w i) (fun w => Y w j)

theorem crossCov_transpose (X : Ω → I → ℝ) (Y : Ω → J → ℝ) :
    (crossCov μ X Y).transpose = crossCov μ Y X := by
  ext j i
  exact cov_symm μ _ _

def linVec [Fintype I] (M : Matrix J I ℝ) (X : Ω → I → ℝ) (w : Ω) (j : J) :
    ℝ := ∑ i, M j i * X w i

theorem linVec_memLp [Fintype I] (M : Matrix J I ℝ) (X : Ω → I → ℝ)
    (hx : ∀ i, MemLp (fun w => X w i) 2 μ) (j : J) :
    MemLp (fun w => linVec M X w j) 2 μ := by
  simpa only [linVec, Finset.sum_apply, Finset.sum_fn] using
    (memLp_finset_sum' Finset.univ (fun i _ => (hx i).const_mul (M j i)))

theorem crossCov_linear [Fintype I] [Fintype J]
    (M : Matrix K I ℝ) (N : Matrix L J ℝ)
    (X : Ω → I → ℝ) (Y : Ω → J → ℝ)
    (hx : ∀ i, MemLp (fun w => X w i) 2 μ)
    (hy : ∀ j, MemLp (fun w => Y w j) 2 μ) (k : K) (l : L) :
    crossCov μ (linVec M X) (linVec N Y) k l =
      ∑ i, ∑ j, M k i * N l j * crossCov μ X Y i j := by
  simpa only [crossCov, linVec, Finset.sum_apply, Finset.sum_fn] using
    cov_weighted_sums μ Finset.univ Finset.univ (M k) (N l)
      (fun i w => X w i) (fun j w => Y w j) (fun i _ => hx i) (fun j _ => hy j)

theorem crossCov_add [Fintype I] (X Y : Ω → I → ℝ)
    (hx : ∀ i, MemLp (fun w => X w i) 2 μ)
    (hy : ∀ i, MemLp (fun w => Y w i) 2 μ) :
    crossCov μ (X+Y) (X+Y) =
      crossCov μ X X + crossCov μ Y Y + crossCov μ X Y + crossCov μ Y X := by
  ext i j
  change cov μ ((fun w => X w i) + fun w => Y w i)
      ((fun w => X w j) + fun w => Y w j) = _
  rw [cov_add_left μ (hx i) (hy i) ((hx j).add (hy j)),
      cov_add_right μ (hx i) (hx j) (hy j),
      cov_add_right μ (hy i) (hx j) (hy j)]
  simp only [crossCov, Matrix.add_apply]
  ring

theorem crossCov_affine [Fintype I] [Fintype J]
    (M : Matrix J I ℝ) (X : Ω → I → ℝ) (Y : Ω → J → ℝ)
    (hx : ∀ i, MemLp (fun w => X w i) 2 μ)
    (hy : ∀ j, MemLp (fun w => Y w j) 2 μ) :
    crossCov μ (linVec M X + Y) (linVec M X + Y) =
      M * crossCov μ X X * M.transpose + crossCov μ Y Y +
        M * crossCov μ X Y + crossCov μ Y X * M.transpose := by
  have hv := fun j => linVec_memLp μ M X hx j
  rw [crossCov_add μ (linVec M X) Y hv hy]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 := crossCov_linear μ M M X X hx hx i j
  have h2 : crossCov μ (linVec M X) Y i j =
      ∑ k, M i k * crossCov μ X Y k j := by
    unfold crossCov linVec
    rw [show (fun w => ∑ k, M i k * X w k) = ∑ k, fun w => M i k * X w k from by
      funext w; simp [Finset.sum_apply]]
    rw [cov_sum_left μ Finset.univ _ _ (fun k _ => (hx k).const_mul _) (hy j)]
    apply Finset.sum_congr rfl
    intro k hk
    simpa using cov_scale μ (M i k) 1 (fun w => X w k) (fun w => Y w j)
  have h3 : crossCov μ Y (linVec M X) i j =
      ∑ k, crossCov μ Y X i k * M j k := by
    unfold crossCov linVec
    rw [show (fun w => ∑ k, M j k * X w k) = ∑ k, fun w => M j k * X w k from by
      funext w; simp [Finset.sum_apply]]
    rw [cov_sum_right μ Finset.univ _ _ (hy i) (fun k _ => (hx k).const_mul _)]
    apply Finset.sum_congr rfl
    intro k hk
    simpa [mul_comm] using cov_scale μ 1 (M j k) (fun w => Y w i) (fun w => X w k)
  rw [h1, h2, h3]
  congr 3
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem crossCov_finite_sum {S : Type*} (s : Finset S)
    (X : S → Ω → I → ℝ) (hx : ∀ k ∈ s, ∀ i,
      MemLp (fun w => X k w i) 2 μ) :
    crossCov μ (∑ k ∈ s, X k) (∑ k ∈ s, X k) =
      ∑ k ∈ s, ∑ l ∈ s, crossCov μ (X k) (X l) := by
  ext i j
  simpa only [crossCov, Finset.sum_apply, Matrix.sum_apply, Finset.sum_fn] using
    cov_two_sums μ s s (fun k w => X k w i) (fun l w => X l w j)
      (fun k hk => hx k hk i) (fun l hl => hx l hl j)

end Matrix

section General
variable {Ω E F : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def finiteCoordinates (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
  (Module.finBasis ℝ V).equivFunL

theorem coordinate_linear (L : E →L[ℝ] F) (x : E) :
    finiteCoordinates F (L x) =
      (finiteCoordinates F).toContinuousLinearMap
        (L ((finiteCoordinates E).symm (finiteCoordinates E x))) := by simp

theorem mean_affine (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : E →L[ℝ] F) (X : Ω → E) (Y : Ω → F)
    (hx : Integrable X μ) (hy : Integrable Y μ) :
    (∫ w, L (X w) + Y w ∂μ) = L (∫ w, X w ∂μ) + ∫ w, Y w ∂μ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [integral_add (L.integrable_comp hx) hy, L.integral_comp_comm hx]

theorem random_operator_law [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (E →L[ℝ] F)] [BorelSpace (E →L[ℝ] F)]
    (μ : Measure Ω) (B : Ω → E →L[ℝ] F) (X : Ω → E) (Y : Ω → F)
    (hw : Measurable (fun w => (B w, X w, Y w))) :
    μ.map (fun w => B w (X w) + Y w) =
      (μ.map (fun w => (B w, X w, Y w))).map
        (fun p : (E →L[ℝ] F) × E × F => p.1 p.2.1 + p.2.2) := by
  symm
  apply Measure.map_map _ hw
  fun_prop

theorem exact_random_increment (f : E → F) (U : Set E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x : E) (X : Ω → E)
    (hs : ∀ w, MapsTo (A01.segment x (X w)) (Icc (0:ℝ) 1) U) :
    ∀ w, f (x+X w) - f x = A01.averageDerivative f x (X w) (X w) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  intro w
  exact A01.exact_increment f U ho hf x (X w) (hs w)

theorem random_remainder_modulus (f : E → F) (U : Set E) (ho : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (x : E) (X : Ω → E) (m : Ω → ℝ)
    (hs : ∀ w, MapsTo (A01.segment x (X w)) (Icc (0:ℝ) 1) U)
    (hm : ∀ w t, t ∈ Icc (0:ℝ) 1 →
      ‖fderiv ℝ f (A01.segment x (X w) t) - fderiv ℝ f x‖ ≤ m w) :
    ∀ w, ‖A01.remainder f x (X w)‖ ≤ m w * ‖X w‖ := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  intro w
  exact A01.remainder_modulus f U ho hf x (X w) (hs w) (m w) (hm w)

end General
end
end LTIntRelease.LTabs.A10
