/- Operational factorization and semantic capacity.
Related numbered paper statements: 214. -/
import LTIntRelease.Chapter04.Core.EnsembleRelation
import Mathlib

namespace LTIntRelease.LTInt.P03

-- One step of simultaneous refinement. All actions are from the declared
-- joint interface. A missing normal successor does not certify correct refusal.
def ensembleRefine {X I : Type*} (F : I → X → X → Prop)
    (E : X → X → Prop) : X → X → Prop :=
  fun x y => E x y ∧ ∀ i,
    (∀ u, F i x u → ∃ v, F i y v ∧ E u v) ∧
    (∀ v, F i y v → ∃ u, F i x u ∧ E u v)

/- Paper statement 214 (partial). -/
theorem ensembleRefine_equivalence {X I : Type*} (F : I → X → X → Prop)
    (E : X → X → Prop) (hE : Equivalence E) :
    Equivalence (ensembleRefine F E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨hE.refl x, fun i => ⟨?_, ?_⟩⟩
    · intro u hu
      exact ⟨u, hu, hE.refl u⟩
    · intro v hv
      exact ⟨v, hv, hE.refl v⟩
  · intro x y h
    refine ⟨hE.symm h.1, fun i => ⟨?_, ?_⟩⟩
    · intro v hv
      obtain ⟨u, hu, he⟩ := (h.2 i).2 v hv
      exact ⟨u, hu, hE.symm he⟩
    · intro u hu
      obtain ⟨v, hv, he⟩ := (h.2 i).1 u hu
      exact ⟨v, hv, hE.symm he⟩
  · intro x y z hxy hyz
    refine ⟨hE.trans hxy.1 hyz.1, fun i => ⟨?_, ?_⟩⟩
    · intro u hu
      obtain ⟨v, hv, huv⟩ := (hxy.2 i).1 u hu
      obtain ⟨w, hw, hvw⟩ := (hyz.2 i).1 v hv
      exact ⟨w, hw, hE.trans huv hvw⟩
    · intro w hw
      obtain ⟨v, hv, hvw⟩ := (hyz.2 i).2 w hw
      obtain ⟨u, hu, huv⟩ := (hxy.2 i).2 v hv
      exact ⟨u, hu, hE.trans huv hvw⟩

/- Paper statement 214 (partial). -/
theorem ensembleRefine_mono {X I : Type*} (F : I → X → X → Prop)
    {E E' : X → X → Prop} (h : ∀ x y, E x y → E' x y) :
    ∀ x y, ensembleRefine F E x y → ensembleRefine F E' x y := by
  intro x y hxy
  refine ⟨h x y hxy.1, fun i => ⟨?_, ?_⟩⟩
  · intro u hu
    obtain ⟨v, hv, he⟩ := (hxy.2 i).1 u hu
    exact ⟨v, hv, h u v he⟩
  · intro v hv
    obtain ⟨u, hu, he⟩ := (hxy.2 i).2 v hv
    exact ⟨u, hu, h u v he⟩

def ensembleRefinement {X I : Type*} (F : I → X → X → Prop)
    (E : X → X → Prop) : ℕ → X → X → Prop
  | 0 => E
  | n+1 => ensembleRefine F (ensembleRefinement F E n)

theorem ensembleRefinement_equivalence {X I : Type*}
    (F : I → X → X → Prop) (E : X → X → Prop)
    (hE : Equivalence E) (n : ℕ) :
    Equivalence (ensembleRefinement F E n) := by
  induction n with
  | zero => exact hE
  | succ n ih => exact ensembleRefine_equivalence F _ ih

/- Paper statement 214 (partial). -/
theorem ensembleRefinement_descending {X I : Type*}
    (F : I → X → X → Prop) (E : X → X → Prop) (n : ℕ) :
    ∀ x y, ensembleRefinement F E (n+1) x y →
      ensembleRefinement F E n x y := by
  intro x y h
  exact h.1

-- Any stable refinement of the independently declared observations remains
-- below every iteration. At a fixed point this is the greatest stable one.
/- Paper statement 214 (partial). -/
theorem ensembleRefinement_greatest {X I : Type*}
    (F : I → X → X → Prop) (E T : X → X → Prop)
    (h0 : ∀ x y, T x y → E x y)
    (hT : ∀ x y, T x y → ensembleRefine F T x y) :
    ∀ n x y, T x y → ensembleRefinement F E n x y := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
      intro x y h
      exact ensembleRefine_mono F ih x y (hT x y h)

/- Paper statement 214 (partial). -/
theorem ensembleRefinement_fixed {X I : Type*}
    (F : I → X → X → Prop) (E : X → X → Prop) (n : ℕ)
    (h : ensembleRefinement F E (n+1) = ensembleRefinement F E n) :
    ∀ x y, ensembleRefinement F E n x y →
      ensembleRefine F (ensembleRefinement F E n) x y := by
  intro x y hxy
  change ensembleRefinement F E (n+1) x y
  rw [h]
  exact hxy

theorem ensemble_refinement_regression_availability :
    ¬ ensembleRefine (fun _ : Unit => fun x y : Bool => x = true ∧ y = true)
      (fun _ _ : Bool => True) true false := by
  intro h
  obtain ⟨v, hv, _⟩ := (h.2 ()).1 true ⟨rfl, rfl⟩
  exact Bool.noConfusion hv.1

end LTIntRelease.LTInt.P03

