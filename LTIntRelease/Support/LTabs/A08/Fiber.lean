/- Shared formal support for the paper results.
In the paper: Section 1.3.
Related paper statements: Definition 31. -/
import LTIntRelease.Support.LTabs.A08.Core

namespace LTIntRelease.LTabs.A08
section LinearFibers
variable {P Z ι : Type*} {Y : ι → Type*}
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Z] [Module ℝ Z]
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)]

/- Paper: Definition 31 "Neutral and orbital directions" (Section 1.3). -/
def jointKernel (D : ∀ i, P →ₗ[ℝ] Y i) : Submodule ℝ P where
  carrier := {v | ∀ i, D i v = 0}
  zero_mem' := by intro i; exact map_zero (D i)
  add_mem' := by intro a b ha hb i; rw [map_add, ha i, hb i, add_zero]
  smul_mem' := by intro r a ha i; rw [map_smul, ha i, smul_zero]

/- Paper: Definition 31 "Neutral and orbital directions" (Section 1.3). -/
theorem jointKernel_mem (D : ∀ i, P →ₗ[ℝ] Y i) (v : P) :
    v ∈ jointKernel D ↔ ∀ i, D i v = 0 := Iff.rfl

theorem factor_kernel (J : P →ₗ[ℝ] Z) (D : ∀ i, Z →ₗ[ℝ] Y i) :
    jointKernel (fun i => (D i).comp J) = (jointKernel D).comap J := by
  ext v
  rfl

theorem factor_kernel_inclusion (J : P →ₗ[ℝ] Z) (D : ∀ i, Z →ₗ[ℝ] Y i) :
    LinearMap.ker J ≤ jointKernel (fun i => (D i).comp J) := by
  intro v hv
  change J v = 0 at hv
  intro i
  change D i (J v) = 0
  rw [hv, map_zero]

theorem kernel_orbit_iff (J : P →ₗ[ℝ] Z) (D : ∀ i, Z →ₗ[ℝ] Y i)
    (L : Submodule ℝ P) (hL : L ≤ LinearMap.ker J) :
    jointKernel (fun i => (D i).comp J) = L ↔
      LinearMap.ker J = L ∧ LinearMap.range J ⊓ jointKernel D = ⊥ := by
  constructor
  · intro h
    have hk : LinearMap.ker J = L :=
      le_antisymm (h ▸ factor_kernel_inclusion J D) hL
    refine ⟨hk, le_antisymm ?_ bot_le⟩
    intro z hz
    obtain ⟨v, hv⟩ := hz.1
    have hm : v ∈ jointKernel (fun i => (D i).comp J) := by
      intro i
      change D i (J v) = 0
      rw [hv]
      exact hz.2 i
    rw [h, ← hk] at hm
    change J v = 0 at hm
    exact (Submodule.mem_bot ℝ).mpr (hv.symm.trans hm)
  · rintro ⟨hk, hn⟩
    apply le_antisymm
    · intro v hv
      have hz : J v ∈ LinearMap.range J ⊓ jointKernel D :=
        ⟨⟨v,rfl⟩, fun i => hv i⟩
      rw [hn] at hz
      have hzero : J v = 0 := (Submodule.mem_bot ℝ).mp hz
      rw [← hk]
      exact hzero
    · exact hL.trans (factor_kernel_inclusion J D)

theorem orbit_kernel_of_separates (J : P →ₗ[ℝ] Z) (D : ∀ i, Z →ₗ[ℝ] Y i)
    (L : Submodule ℝ P) (hk : LinearMap.ker J = L)
    (hsep : ∀ z ∈ LinearMap.range J, (∀ i, D i z = 0) → z = 0) :
    jointKernel (fun i => (D i).comp J) = L := by
  apply (kernel_orbit_iff J D L (le_of_eq hk.symm)).2
  refine ⟨hk, le_antisymm ?_ bot_le⟩
  intro z hz
  exact (Submodule.mem_bot ℝ).mpr (hsep z hz.1 hz.2)

end LinearFibers
end LTIntRelease.LTabs.A08
