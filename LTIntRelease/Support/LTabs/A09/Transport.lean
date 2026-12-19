/- Shared formal support for the paper results. -/
import LTIntRelease.Support.LTabs.A02.Norms
import LTIntRelease.Support.LTabs.A06.Operations

namespace LTIntRelease.LTabs.A09
open scoped BigOperators
open Set
open LTIntRelease.LTabs.A01 LTIntRelease.LTabs.A02 LTIntRelease.LTabs.A06
noncomputable section

variable {X Y : ℕ → Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (Y l)] [∀ l, NormedSpace ℝ (Y l)]

def changedRun (C : ∀ l, X l ≃L[ℝ] Y l)
    (F : ∀ l, X l → X (l+1)) (x : X 0) (L : ℕ) : Y L :=
  simpleRun (fun l => changeStep (C l).toEquiv (C (l+1)).toEquiv (F l)) L (C 0 x)

theorem pair_transport (C : ∀ l, X l ≃L[ℝ] Y l)
    (F U : ∀ l, X l → X (l+1)) (x y : X 0) (L : ℕ) :
    changedRun C F x L = C L (simpleRun F L x) ∧
    changedRun C U y L = C L (simpleRun U L y) ∧
    changedRun C U y L - changedRun C F x L =
      C L (simpleRun U L y - simpleRun F L x) := by
  have hf := changeRun (fun l => (C l).toEquiv) F x L
  have hu := changeRun (fun l => (C l).toEquiv) U y L
  refine ⟨hf,hu,?_⟩
  change _ = _
  rw [show changedRun C F x L = _ from hf,
      show changedRun C U y L = _ from hu,map_sub]
  rfl

theorem pair_readout {V : Type*} [AddGroup V]
    (C : ∀ l, X l ≃L[ℝ] Y l) (F U : ∀ l, X l → X (l+1))
    (x y : X 0) (L : ℕ) (H : X L → V) :
    (H ∘ (C L).symm) (changedRun C F x L) = H (simpleRun F L x) ∧
    (H ∘ (C L).symm) (changedRun C U y L) = H (simpleRun U L y) ∧
    (H ∘ (C L).symm) (changedRun C U y L) -
      (H ∘ (C L).symm) (changedRun C F x L) =
      H (simpleRun U L y) - H (simpleRun F L x) := by
  obtain ⟨hf,hu,_⟩ := pair_transport C F U x y L
  simp [hf,hu,Function.comp_def]

theorem pair_admissible (C : ∀ l, X l ≃L[ℝ] Y l)
    (F : ∀ l, X l → X (l+1)) (D : ∀ l, Set (X l)) (x : X 0) (L : ℕ) :
    runAdmissible (fun l => changeStep (C l).toEquiv (C (l+1)).toEquiv (F l))
      (fun l => changeDomain (C l).toEquiv (D l)) (C 0 x) L ↔
      runAdmissible F D x L :=
  changeRunDomain (fun l => (C l).toEquiv) F D x L

theorem propagate_change (C : ∀ l, X l ≃L[ℝ] Y l)
    (B : ∀ l, X l →L[ℝ] X (l+1)) (a k : ℕ) (v : X a) :
    propagate (fun l => conjugateCLM (C l) (C (l+1)) (B l)) a k (C a v) =
      C (a+k) (propagate B a k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change C (a+k+1) (B (a+k) ((C (a+k)).symm
      (propagate (fun l => conjugateCLM (C l) (C (l+1)) (B l)) a k (C a v)))) =
      C (a+k+1) (B (a+k) (propagate B a k v))
    rw [ih, ContinuousLinearEquiv.symm_apply_apply]

theorem zero_sum_change (C : ∀ l, X l ≃L[ℝ] Y l)
    (B : ∀ l, X l →L[ℝ] X (l+1)) (r : ∀ l, X (l+1))
    (e : X 0) (L : ℕ) :
    forcedRun (fun l => conjugateCLM (C l) (C (l+1)) (B l))
      (fun l => C (l+1) (r l)) (C 0 e) L = 0 ↔
    forcedRun B r e L = 0 := by
  rw [forcedRun_change]
  constructor
  · intro h
    apply (C L).injective
    simpa using h
  · intro h
    simp [h]

theorem source_norm_change (C : ∀ l, X l ≃L[ℝ] Y l)
    (B : ∀ l, X l →L[ℝ] X (l+1)) (r : ∀ l, X (l+1)) (L : ℕ) (j : Fin L) :
    transportedNorm (C L)
      (sourceAt (fun l => conjugateCLM (C l) (C (l+1)) (B l))
        (fun l => C (l+1) (r l)) L j) = ‖sourceAt B r L j‖ := by
  rw [sourceAt_change]
  simp [transportedNorm]

theorem initial_contribution_change (C : ∀ l, X l ≃L[ℝ] Y l)
    (B : ∀ l, X l →L[ℝ] X (l+1)) (e : X 0) (L : ℕ) :
    linProp (fun l => conjugateCLM (C l) (C (l+1)) (B l)) L (C 0 e) =
      C L (linProp B L e) := by
  induction L with
  | zero => rfl
  | succ l ih =>
    simp only [linProp_succ,ContinuousLinearMap.comp_apply,ih]
    simp [conjugateCLM]

theorem propagation_operator_change (C : ∀ l, X l ≃L[ℝ] Y l)
    (B : ∀ l, X l →L[ℝ] X (l+1)) (a k : ℕ) :
    propagate (fun l => conjugateCLM (C l) (C (l+1)) (B l)) a k =
      conjugateCLM (C a) (C (a+k)) (propagate B a k) := by
  ext v
  obtain ⟨u,rfl⟩ := (C a).surjective v
  rw [propagate_change]
  simp [conjugateCLM]

theorem initial_norm_change (C : ∀ l, X l ≃L[ℝ] Y l)
    (B : ∀ l, X l →L[ℝ] X (l+1)) (e : X 0) (L : ℕ) :
    transportedNorm (C L)
      (linProp (fun l => conjugateCLM (C l) (C (l+1)) (B l)) L (C 0 e)) =
      ‖linProp B L e‖ := by
  rw [initial_contribution_change]
  simp [transportedNorm]

theorem pair_step_domains (C : ∀ l, X l ≃L[ℝ] Y l)
    (D U : ∀ l, Set (X l)) (x y : ∀ l, X l) (l : ℕ) :
    (C l (x l) ∈ changeDomain (C l).toEquiv (D l) ∧
     C l (y l) ∈ changeDomain (C l).toEquiv (D l) ∧
     C l (y l) ∈ changeDomain (C l).toEquiv (U l)) ↔
    (x l ∈ D l ∧ y l ∈ D l ∧ y l ∈ U l) := by
  rw [show C l (x l) = (C l).toEquiv (x l) from rfl, show C l (y l) = (C l).toEquiv (y l) from rfl]
  simp only [changeDomain_iff]

section Smooth
variable [∀ l, CompleteSpace (X l)] [∀ l, CompleteSpace (Y l)]

/-- The mean derivative is computed along the actual pair, not fixed across interventions. -/
theorem pair_exact_transport (C : ∀ l, X l ≃L[ℝ] Y l)
    (F U : ∀ l, X l → X (l+1)) (x y : ∀ l, X l)
    (D : ∀ l, Set (X l)) (ho : ∀ l, IsOpen (D l))
    (hf : ∀ l, ContDiffOn ℝ 1 (F l) (D l))
    (hs : ∀ l, MapsTo (segment (x l) (y l-x l)) (Icc (0:ℝ) 1) (D l))
    (hx : ∀ l, x (l+1)=F l (x l)) (hy : ∀ l, y (l+1)=U l (y l)) (L : ℕ) :
    let B := fun l => averageDerivative (F l) (x l) (y l-x l)
    let B' := fun l => averageDerivative (linChange (C l) (C (l+1)) (F l))
        (C l (x l)) (C l (y l)-C l (x l))
    let r := fun l => localDifference (F l) (U l) (y l)
    let r' := fun l => localDifference (linChange (C l) (C (l+1)) (F l))
        (linChange (C l) (C (l+1)) (U l)) (C l (y l))
    (∀ l, B' l = conjugateCLM (C l) (C (l+1)) (B l)) ∧
    (∀ l, r' l = C (l+1) (r l)) ∧
    C L (y L)-C L (x L) =
      linProp B' L (C 0 (y 0)-C 0 (x 0)) + ∑ j : Fin L, sourceAt B' r' L j := by
  dsimp only
  have hb : ∀ l, averageDerivative (linChange (C l) (C (l+1)) (F l))
        (C l (x l)) (C l (y l)-C l (x l)) =
      conjugateCLM (C l) (C (l+1)) (averageDerivative (F l) (x l) (y l-x l)) := by
    intro l
    rw [← map_sub]
    exact averageDerivative_change (C l) (C (l+1)) (F l) (D l)
      (ho l) (hf l) (x l) (y l-x l) (hs l)
  have hr : ∀ l, localDifference (linChange (C l) (C (l+1)) (F l))
        (linChange (C l) (C (l+1)) (U l)) (C l (y l)) =
      C (l+1) (localDifference (F l) (U l) (y l)) := by
    intro l
    exact defect_change (C l) (C (l+1)) (F l) (U l) (y l)
  refine ⟨hb,hr,?_⟩
  have hi : ∀ l, F l (y l)-F l (x l)=
      averageDerivative (F l) (x l) (y l-x l) (y l-x l) := by
    intro l
    have h := exact_increment (F l) (D l) (ho l) (hf l) (x l) (y l-x l) (hs l)
    rwa [show x l+(y l-x l)=y l by abel] at h
  have he := neutral_run_as_forced F U x y
    (fun l => averageDerivative (F l) (x l) (y l-x l)) hx hy hi L
  simp_rw [hb,hr,← map_sub]
  rw [← forcedRun_formula_fin,forcedRun_change,← he]

theorem pair_step_exact (C : ∀ l, X l ≃L[ℝ] Y l)
    (F U : X 0 → X 1) (x y : X 0) (D : Set (X 0))
    (ho : IsOpen D) (hf : ContDiffOn ℝ 1 F D)
    (hs : MapsTo (segment x (y-x)) (Icc (0:ℝ) 1) D) :
    C 1 (U y)-C 1 (F x) =
      averageDerivative (linChange (C 0) (C 1) F)
        (C 0 x) (C 0 y-C 0 x) (C 0 y-C 0 x) +
      localDifference (linChange (C 0) (C 1) F) (linChange (C 0) (C 1) U) (C 0 y) := by
  have he := local_split_average F U D ho hf x y hs
  have hb := averageDerivative_change (C 0) (C 1) F D ho hf x (y-x) hs
  have hd := defect_change (C 0) (C 1) F U y
  have he' := congrArg (C 1) he
  rw [map_sub,map_add] at he'
  calc
    _ = C 1 (averageDerivative F x (y-x) (y-x)) +
        C 1 (localDifference F U y) := he'
    _ = _ := by
      rw [← map_sub (C 0),hb]
      change _ = conjugateCLM (C 0) (C 1) (averageDerivative F x (y-x)) (C 0 (y-x)) +
        (linChange (C 0) (C 1) U (C 0 y)-linChange (C 0) (C 1) F (C 0 y))
      rw [hd]
      simp [conjugateCLM, localDifference]

end Smooth
end
end LTIntRelease.LTabs.A09
