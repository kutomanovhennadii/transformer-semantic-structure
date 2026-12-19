/- Formation and reuse of semantic structures.
Related numbered paper statements: 379, 380, 381, 382. -/
import LTIntRelease.Chapter06.Core.LegacyCommonKernelBasis

import LTIntRelease.Chapter06.Core.LegacyResourceRegularizedReader

import LTIntRelease.Chapter06.Core.LegacyGeneralResource

namespace LTIntRelease.LTInt.P05

open Matrix Finset

open scoped BigOperators

noncomputable section

variable {V O J X : Type} [Fintype V] [DecidableEq V] [Fintype O] [Fintype J]
  [Fintype X] {r : ℕ}

/- Paper statements 379 (partial), 380 (partial). -/
theorem resource_kernel_code_and_all_reads [DecidableEq J] (old : Matrix J V ℝ)
    (room : r ≤ Module.finrank ℝ (resourceFullReadKernel old))
    (A : Matrix O (Fin r) ℝ) (eps : ℝ) (he : 0 < eps) :
    ∃ (P : Matrix V V ℝ) (E : Matrix V (Fin r) ℝ), E.transpose * E = 1 ∧
      ∀ v h, let w := v-P.mulVec v+E.mulVec ((resourceGramRoot A eps).mulVec h)
             old.mulVec w = old.mulVec v ∧
             resourceGramReader A eps he (E.transpose.mulVec w) = A.mulVec h := by
  obtain ⟨P,E,_,_,iso,hread⟩ := resource_full_kernel_replacement old r room
  refine ⟨P,E,iso,?_⟩
  intro v h
  obtain ⟨ho, hn⟩ := hread v ((resourceGramRoot A eps).mulVec h)
  exact ⟨ho, (congrArg (resourceGramReader A eps he) hn).trans
    (resource_gram_reader_exact A eps he h)⟩

/- Paper statements 380 (partial), 381 (partial). -/
theorem resource_exact_installation {Θ Saved R : Type} [Preorder R]
    (allowed : Θ → Prop) (old : Θ → Saved) (other : Θ → R)
    (cost : Θ → ℝ) (target : Θ → X → O → ℝ) (θ : Θ)
    (A : Matrix O (Fin r) ℝ) (μ : X → ℝ) (h : X → Fin r → ℝ)
    (base : X → O → ℝ)
    (orth : ∀ i j, ∑ x, μ x*h x i*h x j = if i=j then 1 else 0)
    (original : ∀ x, target θ x = base x + A.mulVec (h x))
    (install : Matrix (Fin r) (Fin r) ℝ → ((Fin r → ℝ) →ₗ[ℝ] (O → ℝ)) → Θ)
    (slot : ∀ (K : Matrix (Fin r) (Fin r) ℝ) (B : (Fin r → ℝ) →ₗ[ℝ] (O → ℝ)),
      Function.Injective K.mulVec →
      (∀ v w, resourceVectorNorm (B v-B w) ≤ resourceVectorNorm (v-w)) →
      allowed (install K B) ∧ old (install K B) = old θ ∧
      other (install K B) ≤ other θ ∧
      (∀ x, target (install K B) x = base x + B (K.mulVec (h x))) ∧
      cost (install K B) ≤ Real.sqrt (∑ x, μ x*resourceVectorSq (K.mulVec (h x))))
    (a ρ : ℝ) (ha : 0 < a) (energy : resourceMatrixEnergy A = a^2)
    (hρ : 0 < ρ) (hlt : ρ < 1) :
    ∃ φ, economicCompetitor allowed (fun t => (old t, target t)) other θ φ ∧
      cost φ < a/ρ := by
  obtain ⟨eps,he,hgap⟩ := resource_regularized_below_nonpositive_threshold
    a (Fintype.card (Fin r) : ℝ) ρ ha (by positivity) hρ hlt
  let K := resourceGramRoot A eps
  let B := resourceGramReader A eps he
  have hinj : Function.Injective K.mulVec := resource_gram_root_injective A eps he
  obtain ⟨ok,keep,price,read,bill⟩ := slot K B hinj (resource_gram_reader_lipschitz A eps he)
  have exactTarget : target (install K B) = target θ := by
    funext x
    exact (read x).trans ((congrArg (base x + ·) (resource_gram_reader_exact A eps he (h x))).trans
      (original x).symm)
  refine ⟨install K B, ⟨ok, Prod.ext keep exactTarget, price⟩, bill.trans_lt ?_⟩
  unfold K
  rw [resource_regularized_record_rms A eps μ h orth, energy]
  exact hgap

-- The old comparison only uses the two inequalities derived from
-- the original group deletion. No new sign premise is introduced.

/- Paper statements 381 (partial), 382 (partial). -/
theorem resource_actual_ideal_sign {Θ Saved R H : Type} [Preorder R]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (allowed : Θ → Prop) (mastered : Θ → Saved) (other : Θ → R) (cost : Θ → ℝ)
    (θ : Θ) (y d : H) (b B ρ : ℝ) (ha : 0 < ‖y‖) (hρ : 0 ≤ ρ) (hlt : ρ < 1)
    (hy : ‖y‖ ≤ b+ρ*B) (hd : ‖d‖ ≤ ρ*B) (bill : cost θ = b+B)
    (ideal : economicNoStrictImprovement allowed mastered other cost θ)
    (alt : 0 < ρ → ∃ φ, economicCompetitor allowed mastered other θ φ ∧ cost φ < ‖y‖/ρ) :
    0 < economicDirected y d := by
  refine resource_ideal_forces_positive_reaction allowed mastered other cost θ
    ‖y‖ ρ _ ha hρ hlt ideal ?_ alt
  rw [bill]
  exact economic_general_directed_bound y d ha b B ρ hρ hlt hy hd

end

end LTIntRelease.LTInt.P05

