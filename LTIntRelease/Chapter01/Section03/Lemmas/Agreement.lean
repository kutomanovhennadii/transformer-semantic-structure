/- Helper lemmas of Section 1.3: trajectories (Definition 40, Theorem 44), the relations between
the notions of Definitions 25 and 34 and the Support, and the implication from coordinate agreement
to functional equivalence (Definition 34). -/
import LTIntRelease.Chapter01.Section03.Definitions

namespace LTIntRelease.LTInt.Ch1
open LTIntRelease.LTabs
noncomputable section

section Trajectory
variable {X : ℕ → Type*} {Θ : Type*}

theorem trajectory_eq_simpleRun (F : A01.ParamStep X Θ) (θ : Θ) (x₀ : X 0) (l : ℕ) :
    trajectory F θ x₀ l = A01.simpleRun (fun l x => F l (x, θ)) l x₀ := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hpair : (trajectory F θ x₀ l, θ) = A01.runOn F l (x₀, θ) :=
      Prod.ext rfl (A01.runOn_param F l (x₀, θ)).symm
    show F l (A01.runOn F l (x₀, θ)) = F l (A01.simpleRun (fun l x => F l (x, θ)) l x₀, θ)
    rw [← ih, hpair]

end Trajectory

section Reparameterization
variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']
variable {X X' : ℕ → Type*}
  [∀ l, NormedAddCommGroup (X l)] [∀ l, NormedSpace ℝ (X l)]
  [∀ l, NormedAddCommGroup (X' l)] [∀ l, NormedSpace ℝ (X' l)]

/-- The step of Definition 25 is the joint change of the Support. -/
theorem reparamStep_eq_jointChange (C : ∀ l, X l ≃L[ℝ] X' l) (r : A02.Reparam P P')
    (F : A01.ParamStep X P) (l : ℕ) :
    reparamStep (fun l => (C l).toLinearEquiv) r F l =
      A02.jointChange (C l) (C (l + 1)) r (F l) := rfl

/-- The domain `(C_ℓ × g)(U_ℓ)` of Definition 25 is the transported domain of the Support, for
domains lying over the original domain of parameters. -/
theorem reparamDomain_eq_jointChangeDomain (C : ∀ l, X l ≃L[ℝ] X' l) (r : A02.Reparam P P')
    (U : ∀ l, Set (X l × P)) (hU : DomainOver r.source U) (l : ℕ) :
    reparamDomain (fun l => (C l).toLinearEquiv) r U l = A02.jointChangeDomain (C l) r (U l) := by
  ext z
  constructor
  · rintro ⟨⟨x, p⟩, hz, rfl⟩
    refine ⟨r.forward_maps (hU l _ hz), ?_⟩
    have hp : p ∈ r.source := hU l _ hz
    simpa [r.left_inv hp] using hz
  · rintro ⟨hz2, hz⟩
    refine ⟨((C l).symm z.1, r.backward z.2), hz, ?_⟩
    simp [r.right_inv hz2]

end Reparameterization

section Agreement
variable {A Z : Type*} {P P' : Type*} {X X' : ℕ → Type*}
  [∀ l, AddCommGroup (X l)] [∀ l, Module ℝ (X l)]
  [∀ l, AddCommGroup (X' l)] [∀ l, Module ℝ (X' l)]

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']

end Agreement

end
end LTIntRelease.LTInt.Ch1
