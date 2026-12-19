/- Operational factorization and semantic capacity.
Related numbered paper statements: 181, 182, 196, 202, 207, 217. -/
import LTIntRelease.Chapter04.Core.Core
import Mathlib.RingTheory.Noetherian.Basic

namespace LTIntRelease.LTInt.P03
noncomputable section

-- E232: the descended infinitesimal state field exists uniquely exactly
-- when the parameter derivative is constant on the actual prefix fibers.
/- Paper statements 182 (partial), 196 (full), 202 (partial), 207 (full). -/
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

-- E238: a finite selection from the ACTUAL row set spans every constraint.
-- No arbitrary list of probe rows is asserted to suffice.
/- Paper statements 181 (full), 217 (partial). -/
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
