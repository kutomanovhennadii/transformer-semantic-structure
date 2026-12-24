/- Chapter 8, Section 8.1 of the paper: "From a Linguistic Expression to the Semantic Algebra".
Definition 739, Proposition 741, Definition 742, Proposition 743. -/
import LTIntRelease.Chapter08.Section01.Lemmas

namespace LTIntRelease.LTInt.Ch8
open Finset P01 P01R
noncomputable section
universe u v w x y

/-! ### Definition 739. Semantic classes and quotient operations -/

/- Definition 739: `LanguageAlgebra` in `Section01/Definitions.lean`. -/

/-! ### Proposition 741. The first map -/

/-- Proposition 741. The first map preserves every admissible syntactic composition. For a
bounded semantic depth the operation on classes loses one unit of depth, and the first map
preserves the composition in the same sense. -/
theorem first_map {Q : Type u} (A : LanguageAlgebra.{u, v, w, x, y} Q) :
    (∀ {q : Q} (f : A.sem.Op q) (p : ∀ i, A.Parse (A.sem.arg f i)) (z : A.Parse q),
      A.syn f p = some z →
        A.quotientOp f (fun i => A.firstMap _ (p i)) = some (A.firstMap q z)) ∧
    (∀ (n : ℕ) {q : Q} (f : A.sem.Op q),
      ∃! g : (∀ i, A.GradedClass (n + 1) (A.sem.arg f i)) → Option (A.GradedClass n q),
        (∀ a : ∀ i, A.Content (A.sem.arg f i),
          g (fun i => A.gradedClassOf (n + 1) _ (a i)) =
            (A.sem.run f a).map (A.gradedClassOf n q)) ∧
        ∀ (p : ∀ i, A.Parse (A.sem.arg f i)) (z : A.Parse q), A.syn f p = some z →
          g (fun i => A.gradedClassOf (n + 1) _ (A.content _ (p i))) =
            some (A.gradedClassOf n q (A.content q z))) := by
  refine ⟨?_, ?_⟩
  · intro q f p z hz
    have h1 := A.quotientOp_classOf f (fun i => A.content _ (p i))
    have h2 := A.compositional f p z hz
    show A.quotientOp f (fun i => A.classOf _ (A.content _ (p i))) =
      some (A.classOf q (A.content q z))
    rw [h1, h2]
    rfl
  · intro n q f
    let g0 : (∀ i, A.GradedClass (n + 1) (A.sem.arg f i)) → Option (A.GradedClass n q) :=
      fun s => (A.sem.run f (fun i => (s i).out)).map (A.gradedClassOf n q)
    have key : ∀ a : ∀ i, A.Content (A.sem.arg f i),
        g0 (fun i => A.gradedClassOf (n + 1) _ (a i)) =
          (A.sem.run f a).map (A.gradedClassOf n q) := by
      intro a
      refine first_map_graded_map_eq A n ?_
      apply graded_congr A.sem A.obs f
      intro i
      exact Quotient.exact (Quotient.out_eq (A.gradedClassOf (n + 1) _ (a i)))
    refine ⟨g0, ⟨key, ?_⟩, ?_⟩
    · intro p z hz
      refine (key (fun i => A.content _ (p i))).trans ?_
      rw [A.compositional f p z hz]
      rfl
    · rintro g' ⟨hg', -⟩
      funext s
      have hs : s = fun i => A.gradedClassOf (n + 1) _ ((s i).out) := by
        funext i
        exact (Quotient.out_eq (s i)).symm
      exact (congrArg g' hs).trans ((hg' (fun i => (s i).out)).trans
        ((key (fun i => (s i).out)).symm.trans (congrArg g0 hs.symm)))

/-! ### Definition 742. Joint states of roles -/

/- Definition 742: `strictApply`, `JointHistory`, `State`, `value`, `step`, `compose` in
`Section01/Definitions.lean`. -/

/-! ### Proposition 743. Composition of joint semantic operations -/

/-- Proposition 743. Composition of joint semantic operations: items 1-5. -/
theorem joint_composition {V : Type u} [DecidableEq V] {C : V → Type v}
    [∀ r, Fintype (C r)] [∀ r, DecidableEq (C r)] (T : JointHistory V C)
    (m : ∀ i, T.State i → ℝ) (_hm0 : ∀ s, 0 ≤ m 0 s)
    (hm : ∀ i t, m (i + 1) t = ∑ s, stepMatrix (T.step i) t s * m i s) :
    -- 1. mass is preserved
    (∀ i, ∑ t, m (i + 1) t = ∑ s, m i s) ∧
    -- 2. the composition law of the step matrices
    (∀ i, chainProduct (fun k => stepMatrix (T.step k)) i = stepMatrix (T.compose i)) ∧
    -- 3. the joint law of the preserved roles and of the result is the image of the initial mass
    (∀ i t, m i t = ∑ s ∈ univ.filter (fun s => T.compose i s = t), m 0 s) ∧
    -- 4. all uses of a role refer to one value: that of the initial state, or that obtained when
    -- the role was formed
    (∀ i ≤ T.length, ∀ k ≤ i, ∀ r, r ∈ T.live k → r ∈ T.live i → ∀ s,
      T.value (T.compose i s) r = T.value (T.compose k s) r) ∧
    -- 5. stochastic kernels are composed in the same way
    (∀ (K : ∀ i, Matrix (T.State (i + 1)) (T.State i) ℝ), (∀ i, IsStochastic (K i)) →
      ∀ μ : ∀ i, T.State i → ℝ, (∀ i t, μ (i + 1) t = ∑ s, K i t s * μ i s) →
        (∀ i, ∑ t, μ (i + 1) t = ∑ s, μ i s) ∧
        (∀ i, IsStochastic (chainProduct K i)) ∧
        ∀ i t, μ i t = ∑ s, chainProduct K i t s * μ 0 s) := by
  have item2 : ∀ i, chainProduct (fun k => stepMatrix (T.step k)) i = stepMatrix (T.compose i) := by
    intro i
    induction i with
    | zero =>
      ext y x
      simp [chainProduct, stepMatrix, JointHistory.compose, Matrix.one_apply]
    | succ i ih =>
      show stepMatrix (T.step i) * chainProduct (fun k => stepMatrix (T.step k)) i =
        stepMatrix (T.compose (i + 1))
      rw [ih]
      exact joint_composition_stepMatrix_comp (T.compose i) (T.step i)
  refine ⟨?_, item2, ?_, ?_, ?_⟩
  · intro i
    exact joint_composition_mass (stepMatrix (T.step i))
      (fun x => joint_composition_stepMatrix_col _ x) (m i) (m (i + 1)) (hm i)
  · intro i t
    rw [joint_composition_vec (X := T.State) (fun k => stepMatrix (T.step k)) m hm i t, item2 i]
    simp only [stepMatrix, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : t = T.compose i s
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  · intro i
    induction i with
    | zero =>
      intro _ k hk r _ _ s
      have : k = 0 := by omega
      subst this
      rfl
    | succ i ih =>
      intro hil k hk r hrk hri s
      have hi : i < T.length := by omega
      rcases Nat.lt_or_ge i k with hlt | hle
      · have : k = i + 1 := by omega
        subst this
        rfl
      · have hne : r ≠ T.result i := fun h => T.result_fresh i hi k hle (h ▸ hrk)
        have hrI : r ∈ T.live i := by
          rcases Finset.mem_insert.mp (T.live_succ i hi hri) with h | h
          · exact absurd h hne
          · exact h
        rw [show T.compose (i + 1) s = T.step i (T.compose i s) from rfl,
          joint_composition_step_value T _ hri hne]
        exact ih (by omega) k hle r hrk hrI s
  · intro K hK μ hμ
    exact ⟨fun i => joint_composition_mass (K i) (fun x => (hK i).2 x) (μ i) (μ (i + 1)) (hμ i),
      joint_composition_chain_stochastic (X := T.State) K hK,
      joint_composition_vec (X := T.State) K μ hμ⟩

end
end LTIntRelease.LTInt.Ch8
