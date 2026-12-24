/- Auxiliary lemmas for the proofs of Section 8.1 of the paper. They are not statements of the paper;
the statements are in `Section01.lean`. -/
import LTIntRelease.Chapter08.Section01.Definitions

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R
noncomputable section
universe u v w x y

/-! ### Definition 739. Semantic classes and quotient operations -/

namespace LanguageAlgebra
variable {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q)

/-- `f̄` is induced by `f` (Theorem 137): it does not depend on the representatives. -/
theorem quotientOp_classOf {q : Q} (f : A.sem.Op q) (a : ∀ i, A.Content (A.sem.arg f i)) :
    A.quotientOp f (fun i => A.classOf _ (a i)) = (A.sem.run f a).map (A.classOf q) :=
  quotient_operation_wellDefined A.sem A.obs f _ a
    (fun i => Quotient.exact (Quotient.out_eq (A.classOf _ (a i))))

end LanguageAlgebra

/-! ### Proposition 741. The first map -/

/-- First map: k-equivalent optional contents have equal images among the k-classes. -/
theorem first_map_graded_map_eq {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) (n : ℕ)
    {q : Q} {a b : Option (A.Content q)} (h : Graded A.sem A.obs n q a b) :
    a.map (A.gradedClassOf n q) = b.map (A.gradedClassOf n q) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact absurd h (graded_none_some A.sem A.obs b)
  | some a =>
    cases b with
    | none => exact absurd (graded_symm A.sem A.obs h) (graded_none_some A.sem A.obs a)
    | some b => exact congrArg some (Quotient.sound h)

/-! ### Definition 742. Joint states of roles -/

namespace JointHistory
variable {V : Type u} [DecidableEq V] {C : V → Type v} (T : JointHistory V C)

end JointHistory

/-! ### Proposition 743. Composition of joint semantic operations -/

/-- Joint composition: each column of a step matrix has sum one. -/
theorem joint_composition_stepMatrix_col {X : Type u} {Y : Type v} [Fintype Y] [DecidableEq Y]
    (G : X → Y) (x : X) : ∑ y, stepMatrix G y x = 1 := by
  simp [stepMatrix]

/-- Joint composition: a kernel with column sums one preserves the total mass. -/
theorem joint_composition_mass {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (K : Matrix Y X ℝ) (hK : ∀ x, ∑ y, K y x = 1) (a : X → ℝ) (b : Y → ℝ)
    (h : ∀ y, b y = ∑ x, K y x * a x) : ∑ y, b y = ∑ x, a x := by
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, hK, one_mul]

/-- Joint composition: the masses of a chain of kernels are the chain product applied to the
initial mass. -/
theorem joint_composition_vec {X : ℕ → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (K : ∀ i, Matrix (X (i + 1)) (X i) ℝ) (m : ∀ i, X i → ℝ)
    (h : ∀ i t, m (i + 1) t = ∑ s, K i t s * m i s) :
    ∀ i t, m i t = ∑ s, chainProduct K i t s * m 0 s := by
  intro i
  induction i with
  | zero => intro t; simp [chainProduct, Matrix.one_apply]
  | succ i ih =>
    intro t
    have ih' : m i = (chainProduct K i).mulVec (m 0) := funext fun t => ih t
    have h' : m (i + 1) = (K i).mulVec (m i) := funext fun t => h i t
    have e : m (i + 1) = (K i * chainProduct K i).mulVec (m 0) := by
      rw [h', ih', Matrix.mulVec_mulVec]
    show m (i + 1) t = ∑ s, (K i * chainProduct K i) t s * m 0 s
    rw [e]
    rfl

/-- Joint composition: a chain product of stochastic kernels is stochastic. -/
theorem joint_composition_chain_stochastic {X : ℕ → Type u} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (K : ∀ i, Matrix (X (i + 1)) (X i) ℝ)
    (hK : ∀ i, IsStochastic (K i)) : ∀ i, IsStochastic (chainProduct K i) := by
  intro i
  induction i with
  | zero =>
    refine ⟨fun y x => ?_, fun x => ?_⟩
    · simp only [chainProduct, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [chainProduct, Matrix.one_apply]
  | succ i ih =>
    refine ⟨fun y x => ?_, fun x => ?_⟩
    · show 0 ≤ (K i * chainProduct K i) y x
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg ((hK i).1 y z) (ih.1 z x)
    · show ∑ y, (K i * chainProduct K i) y x = 1
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ z, ∑ y, K i y z * chainProduct K i z x = ∑ z, chainProduct K i z x := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_mul, (hK i).2 z, one_mul]
        _ = 1 := ih.2 x

/-- Joint composition: the product of two step matrices is the step matrix of the composite. -/
theorem joint_composition_stepMatrix_comp {X : Type u} {Y : Type v} {Z : Type w}
    [Fintype Y] [DecidableEq Y] [DecidableEq Z] (F : X → Y) (G : Y → Z) :
    stepMatrix G * stepMatrix F = stepMatrix (G ∘ F) := by
  ext z x
  rw [Matrix.mul_apply]
  simp only [stepMatrix, Function.comp]
  rw [Finset.sum_eq_single (F x)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Joint composition: a role that is live after the step and is not the new result keeps its
value. -/
theorem joint_composition_step_value {V : Type u} [DecidableEq V] {C : V → Type v}
    (T : JointHistory V C) {i : ℕ} (s : T.State i) {r : V} (hr : r ∈ T.live (i + 1))
    (hne : r ≠ T.result i) : T.value (T.step i s) r = T.value s r := by
  simp [JointHistory.value, JointHistory.step, hr, Ne.symm hne]

end
end LTIntRelease.LTInt.Ch8
