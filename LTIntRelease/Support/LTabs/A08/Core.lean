/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Definition 27, Definition 29, Theorem 33. -/
import Mathlib

namespace LTIntRelease.LTabs.A08
section Actions
variable {P Y Z : Type*}

/- Paper: Definition 27 "Observation and symmetry" (Section 1.3). -/
def Preserves (F : P → Y) (g : P ≃ P) : Prop := ∀ p, F (g p) = F p

theorem preserves_id (F : P → Y) : Preserves F (Equiv.refl P) := fun _ => rfl

theorem preserves_trans (F : P → Y) (g h : P ≃ P)
    (hg : Preserves F g) (hh : Preserves F h) : Preserves F (g.trans h) := by
  intro p
  change F (h (g p)) = F p
  rw [hh, hg]

theorem preserves_symm (F : P → Y) (g : P ≃ P)
    (hg : Preserves F g) : Preserves F g.symm := by
  intro p
  simpa using (hg (g.symm p)).symm

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3). -/
def observationRel (F : P → Y) (p q : P) : Prop := F p = F q

theorem observation_equivalence (F : P → Y) : Equivalence (observationRel F) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem factor_preserves (F : P → Y) (H : Y → Z) (g : P ≃ P)
    (hg : Preserves F g) : Preserves (H ∘ F) g := fun p => congrArg H (hg p)

theorem factor_observation (F : P → Y) (H : Y → Z) (p q : P)
    (h : observationRel F p q) : observationRel (H ∘ F) p q := congrArg H h

theorem factor_reflects (F : P → Y) (H : Y → Z) (hi : Function.Injective H)
    (p q : P) : observationRel (H ∘ F) p q ↔ observationRel F p q :=
  ⟨fun h => hi h, fun h => congrArg H h⟩

/-- Factorization through the image, without assuming an extension or continuity. -/
theorem factor_on_range (F : P → Y) (B : P → Z)
    (h : ∀ p q, F p = F q → B p = B q) :
    ∃! H : Set.range F → Z, ∀ p, H ⟨F p, ⟨p, rfl⟩⟩ = B p := by
  classical
  let H : Set.range F → Z := fun y => B (Classical.choose y.property)
  have hH : ∀ p, H ⟨F p, ⟨p, rfl⟩⟩ = B p := by
    intro p
    apply h
    exact Classical.choose_spec (show F p ∈ Set.range F from ⟨p, rfl⟩)
  refine ⟨H, hH, ?_⟩
  intro K hK
  funext y
  obtain ⟨p, hp⟩ := y.property
  have hy : y = ⟨F p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
  rw [hy, hK, hH]

variable {G : Type*} [Group G] [MulAction G P]

/- Paper: Definition 27 "Observation and symmetry" (Section 1.3). -/
def Invariant (F : P → Y) : Prop := ∀ (g : G) p, F (g • p) = F p

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3). -/
def orbitRel (p q : P) : Prop := ∃ g : G, g • p = q

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3). -/
theorem orbit_equivalence : Equivalence (orbitRel (G:=G) (P:=P)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ⟨1, one_smul G p⟩
  · rintro p q ⟨g, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul g p⟩
  · rintro p q r ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h*g, mul_smul h g p⟩

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3);
   Theorem 33 "Exact and infinitesimal neutrality" (Section 1.3). -/
theorem orbit_in_fiber (F : P → Y) (hF : Invariant (G:=G) F)
    {p q : P} (h : orbitRel (G:=G) p q) : F p = F q := by
  obtain ⟨g, rfl⟩ := h
  exact (hF g p).symm

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3). -/
theorem same_orbit_iff_stabilizes (p : P) (g h : G) :
    g • p = h • p ↔ (h⁻¹*g) • p = p := by
  constructor
  · intro he
    rw [mul_smul, he, inv_smul_smul]
  · intro he
    rw [mul_smul] at he
    have he' := congrArg (fun x : P => h • x) he
    simpa using he'

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3). -/
theorem stabilizer_mul (p : P) (g h : G) (hg : g • p = p) (hh : h • p = p) :
    (g*h) • p = p := by rw [mul_smul, hh, hg]

/- Paper: Definition 29 "Orbit, stabilizer, and fiber of the observation" (Section 1.3). -/
theorem stabilizer_inv (p : P) (g : G) (hg : g • p = p) :
    g⁻¹ • p = p := by
  calc
    g⁻¹ • p = g⁻¹ • (g • p) := congrArg (fun x : P => g⁻¹ • x) hg.symm
    _ = p := inv_smul_smul g p

theorem complete_factor_on (I : P → Z) (F : P → Y) (H : Z → Y)
    (S : Set P) (hf : ∀ p ∈ S, F p = H (I p))
    (hi : Set.InjOn H (I '' S))
    (hc : ∀ p ∈ S, ∀ q ∈ S, I p = I q ↔ orbitRel (G:=G) p q)
    (p q : P) (hp : p ∈ S) (hq : q ∈ S) :
    F p = F q ↔ orbitRel (G:=G) p q := by
  rw [hf p hp, hf q hq, ← hc p hp q hq]
  exact ⟨fun h => hi ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h, congrArg H⟩

theorem ideal_orbit (F : P → Y) (good : Y → Prop)
    (hF : Invariant (G:=G) F) (p : P) (g : G) :
    good (F (g • p)) ↔ good (F p) := by rw [hF]

theorem distinct_ideal (F : P → Y) (good : Y → Prop)
    (hF : Invariant (G:=G) F) (p : P) (hp : good (F p))
    (g : G) (hg : g • p ≠ p) :
    ∃ q, q ≠ p ∧ good (F q) := ⟨g • p, hg, (ideal_orbit F good hF p g).2 hp⟩

end Actions
end LTIntRelease.LTabs.A08
