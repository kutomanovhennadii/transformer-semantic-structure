/- Auxiliary lemmas for the proofs of Section 6.4 of the paper. They are not statements of the paper;
the statements are in `Section04.lean`. -/
import LTIntRelease.Chapter06.Section03
import LTIntRelease.Chapter06.Section04.Lemmas.Contrasts
import LTIntRelease.Chapter06.Section04.Lemmas.Rotation
import LTIntRelease.Chapter06.Section04.Lemmas.Upstream

namespace LTIntRelease.LTInt.Ch6
open scoped InnerProductSpace Topology
open Finset Filter Asymptotics Support
noncomputable section
universe u v

/-- The first event with a nonzero projection, for initial ports with zero projection. -/
theorem first_event {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)
    (p : Difference) {n : ℕ} {V : Fin n → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (G : EventGraph n V) (u : X → C → ∀ k, V k) (h0 : ∀ k ∈ G.initial, D.project p (G.table u k) = 0)
    {o : Fin n} (ho : D.project p (G.table u o) ≠ 0) :
    ∃ k, k ∉ G.initial ∧ D.project p (G.table u k) ≠ 0 ∧ (∀ j < k, D.project p (G.table u j) = 0) ∧
      ¬ G.AffineEvent (fun j (t : X × C) => G.table u j t.1 t.2) k := by
  obtain ⟨k, hk, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n))
    {k | D.project p (G.table u k) ≠ 0} ⟨o, ho⟩
  have hlt : ∀ j < k, D.project p (G.table u j) = 0 := fun j hj => by_contra fun h => hmin j h hj
  refine ⟨k, fun h => hk (h0 k h), hk, hlt, ?_⟩
  rintro ⟨b, L, hb⟩
  exact hk (D.project_affine p (G.parents k) b L (fun j => G.table u j)
    (fun j hj => hlt j (G.parents_lt k j hj)) fun x c => hb (x, c))

end
end LTIntRelease.LTInt.Ch6
