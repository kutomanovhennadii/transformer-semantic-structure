/- Operational factorization and semantic capacity.
In the paper: Sections 3.5, 4.1, 4.2, 4.3.
Related paper statements: Remark 290, Theorem 291, Theorem 312, Theorem 326, Theorem 346,
  Proposition 364. -/
import LTIntRelease.Chapter04.Core.Core
import Mathlib.RingTheory.Noetherian.Basic

namespace LTIntRelease.LTInt.P03
noncomputable section

-- The descended infinitesimal state field exists uniquely exactly
-- when the parameter derivative is constant on the actual prefix fibers.
/- Paper: Theorem 291 "Condition of actual integration" (Section 3.5);
   Theorem 312 "Common factor" (Section 4.1);
   Theorem 326 "Complete interval of sufficient carriers" (Section 4.2);
   Theorem 346 "Descent of a partial operation" (Section 4.3). -/
theorem velocity_factors_iff {O X Y : Type*} (p : O → X) (v : O → Y)
    (hp : Function.Surjective p) :
    (∀ a b,p a=p b → v a=v b) ↔ ∃! u : X → Y, ∀ a,u (p a)=v a := by
  classical
  constructor
  · intro h
    let pick (x : X) := Classical.choose (hp x)
    have hpick (x : X) : p (pick x)=x := Classical.choose_spec (hp x)
    let u (x : X) := v (pick x)
    refine ⟨u,fun a => h _ _ (hpick _),?_⟩
    intro w hw
    funext x
    obtain ⟨a,rfl⟩ := hp x
    exact (hw a).trans ((h _ _ (hpick (p a))).symm)
  · rintro ⟨u,hu,_⟩ a b hab
    rw [← hu a,← hu b,hab]

-- A finite selection from the ACTUAL row set spans every constraint.
-- No arbitrary list of probe rows is asserted to suffice.
/- Paper: Remark 290 "Finiteness of the tangent constraints" (Section 3.5);
   Proposition 364 "Relative module and sufficiency of evaluation" (Section 4.3). -/
theorem finite_constraint_span {H : Type*} [AddCommGroup H] [Module ℝ H]
    [IsNoetherian ℝ H] (S : Set H) :
    ∃ T : Finset H, (↑T : Set H) ⊆ S ∧
      Submodule.span ℝ (↑T : Set H) = Submodule.span ℝ S := by
  classical
  have hfg : (Submodule.span ℝ S).FG := IsNoetherian.noetherian _
  obtain ⟨g,hg⟩ := hfg
  have hm (x : {x // x ∈ g}) : ∃ t : Finset H, (↑t : Set H) ⊆ S ∧
      (x : H) ∈ Submodule.span ℝ (↑t : Set H) := by
    apply Submodule.mem_span_finite_of_mem_span
    rw [← hg]
    exact Submodule.subset_span x.property
  choose t ht hs using hm
  let T := g.attach.biUnion t
  have hsub : (↑T : Set H) ⊆ S := by
    intro x hx
    have hx' : x ∈ T := hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx'
    exact ht y hxy
  refine ⟨T,hsub,le_antisymm (Submodule.span_mono hsub) ?_⟩
  rw [← hg]
  apply Submodule.span_le.2
  intro x hx
  let y : {x // x ∈ g} := ⟨x,hx⟩
  have hty : (↑(t y) : Set H) ⊆ (↑T : Set H) := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_attach _ _,hz⟩
  exact Submodule.span_mono hty (hs y)

end
end LTIntRelease.LTInt.P03
