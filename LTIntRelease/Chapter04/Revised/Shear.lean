/- Operational factorization and semantic capacity.
In the paper: Section 3.4.
Related paper statements: Theorem 269. -/
import Mathlib

/- The causal shear group and its complete invariant. Shears depending only on unchanged anchors add. Two later tables Z and Z' differ by an addition D ∘ H precisely when they agree after a projector onto the kernel of the anchor-difference table H. -/

namespace LTIntRelease.LTInt.P03R

/- Composition of shears with coefficients B and C gives coefficient B + C when the shears preserve the anchors. -/

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4). -/
theorem shear_comp {X A Bc : Type*} [AddCommGroup X] [Add Bc]
    (anchor : X → A) (p : Bc → A → X)
    (hp : ∀ B C a, p (B + C) a = p B a + p C a)
    (hanc : ∀ B x, anchor (x + p B (anchor x)) = anchor x) (B C : Bc) (x : X) :
    (x + p C (anchor x)) + p B (anchor (x + p C (anchor x))) = x + p (B + C) (anchor x) := by
  rw [hanc, hp]; abel

variable {K M N P : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup P] [Module K P]

/- A linear map factors as D ∘ H precisely when it vanishes on the kernel of H. -/

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4). -/
theorem exists_comp_iff_ker_le (H : M →ₗ[K] N) (Z : M →ₗ[K] P) :
    (∃ D : N →ₗ[K] P, Z = D.comp H) ↔ LinearMap.ker H ≤ LinearMap.ker Z := by
  constructor
  · rintro ⟨D, rfl⟩
    exact LinearMap.ker_le_ker_comp H D
  · intro hk
    let Zq : (M ⧸ LinearMap.ker H) →ₗ[K] P := (LinearMap.ker H).liftQ Z hk
    let f : LinearMap.range H →ₗ[K] P := Zq.comp H.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine ⟨g, ?_⟩
    ext m
    have h1 : g (H m) = f ⟨H m, LinearMap.mem_range_self H m⟩ := by
      rw [← hg]; rfl
    rw [LinearMap.comp_apply, h1]
    simp only [f, Zq, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/- For a projector Pr with image ker H, tables Z and Z' are in the same orbit of Z ↦ Z + D ∘ H precisely when Z' ∘ Pr = Z ∘ Pr. -/

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4). -/
theorem shear_orbit_iff (H : M →ₗ[K] N) (Pr : M →ₗ[K] M)
    (hPr : LinearMap.range Pr = LinearMap.ker H) (Z Z' : M →ₗ[K] P) :
    (∃ D : N →ₗ[K] P, Z' = Z + D.comp H) ↔ Z'.comp Pr = Z.comp Pr := by
  have e1 : (∃ D : N →ₗ[K] P, Z' = Z + D.comp H) ↔ ∃ D : N →ₗ[K] P, Z' - Z = D.comp H := by
    constructor
    · rintro ⟨D, hD⟩; exact ⟨D, by rw [hD]; abel⟩
    · rintro ⟨D, hD⟩; exact ⟨D, by rw [← hD]; abel⟩
  rw [e1, exists_comp_iff_ker_le, ← hPr, LinearMap.range_le_ker_iff, LinearMap.sub_comp,
    sub_eq_zero]

end LTIntRelease.LTInt.P03R

