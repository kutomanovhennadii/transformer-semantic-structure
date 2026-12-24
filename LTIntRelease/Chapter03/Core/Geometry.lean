/- Invariants and the geometry of representations.
In the paper: Section 4.2.
Related paper statements: Theorem 323, Theorem 337, Proposition 342. -/
import LTIntRelease.Chapter03.Core.Attention
import LTIntRelease.Support.LTabs.A08.Fiber
import Mathlib.LinearAlgebra.Isomorphisms

namespace LTIntRelease.LTInt.P02
noncomputable section
section Geometry
variable {X S V F : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup F] [Module ℝ F]

def sameDiff (z : X → V) (pi : X → S) : Set V :=
  {d | ∃ x y, pi x = pi y ∧ d = z x-z y}
def diffDiff (z : X → V) (pi : X → S) : Set V :=
  {d | ∃ x y, pi x ≠ pi y ∧ d = z x-z y}
def sameSpan (z : X → V) (pi : X → S) : Submodule ℝ V :=
  Submodule.span ℝ (sameDiff z pi)

/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2). -/
theorem linear_fiber_iff (L : V →ₗ[ℝ] F) (u v : V) :
    L u = L v ↔ u-v ∈ LinearMap.ker L := by
  simp [LinearMap.mem_ker, map_sub, sub_eq_zero]

/- Paper: Proposition 342 "Operator criteria of equality" (Section 4.2). -/
theorem affine_fiber_iff (L : V →ₗ[ℝ] F) (b : F) (u v : V) :
    L u+b = L v+b ↔ u-v ∈ LinearMap.ker L := by
  rw [add_left_inj, linear_fiber_iff]

/- Paper: Theorem 323 "Joint reading" (Section 4.2);
   Proposition 342 "Operator criteria of equality" (Section 4.2). -/
theorem joint_fiber_iff {I : Type*} {Y : I → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)]
    (D : ∀ i, V →ₗ[ℝ] Y i) (u v : V) :
    (∀ i, D i u = D i v) ↔ u-v ∈ LTIntRelease.LTabs.A08.jointKernel D := by
  simp only [LTIntRelease.LTabs.A08.jointKernel_mem, map_sub, sub_eq_zero]

/- Paper: Theorem 337 "Orbit factor of an actual reading" (Section 4.2). -/
def factorEquiv (L : V →ₗ[ℝ] F) :
    (V ⧸ LinearMap.ker L) ≃ₗ[ℝ] LinearMap.range L := L.quotKerEquivRange

theorem factorEquiv_mk (L : V →ₗ[ℝ] F) (u : V) :
    ((factorEquiv L (Submodule.Quotient.mk u)) : F) = L u :=
  L.quotKerEquivRange_apply_mk u

theorem kernel_criterion (z : X → V) (pi : X → S) (L : V →ₗ[ℝ] F) :
    (∀ x y, L (z x) = L (z y) ↔ pi x = pi y) ↔
      sameSpan z pi ≤ LinearMap.ker L ∧
      (∀ d ∈ diffDiff z pi, d ∉ LinearMap.ker L) := by
  constructor
  · intro h
    constructor
    · apply Submodule.span_le.2
      rintro d ⟨x,y,hxy,rfl⟩
      exact (linear_fiber_iff L _ _).1 ((h x y).2 hxy)
    · rintro d ⟨x,y,hxy,rfl⟩ hd
      exact hxy ((h x y).1 ((linear_fiber_iff L _ _).2 hd))
  · rintro ⟨hSame,hDiff⟩ x y
    constructor
    · intro hl
      by_contra hn
      exact hDiff (z x-z y) ⟨x,y,hn,rfl⟩ ((linear_fiber_iff L _ _).1 hl)
    · intro hp
      apply (linear_fiber_iff L _ _).2
      apply hSame
      exact Submodule.subset_span ⟨x,y,hp,rfl⟩

theorem linear_obstruction (z : X → V) (pi : X → S)
    (d : V) (hd : d ∈ diffDiff z pi) (hs : d ∈ sameSpan z pi) (L : V →ₗ[ℝ] F) :
    ¬ (∀ x y, L (z x) = L (z y) ↔ pi x = pi y) := by
  intro h
  have hh := (kernel_criterion z pi L).1 h
  exact hh.2 d hd (hh.1 hs)

theorem abstract_quotient_separates (z : X → V) (pi : X → S)
    (h : ∀ d ∈ diffDiff z pi, d ∉ sameSpan z pi) :
    ∀ x y, (sameSpan z pi).mkQ (z x) = (sameSpan z pi).mkQ (z y) ↔
      pi x = pi y := by
  apply (kernel_criterion z pi (sameSpan z pi).mkQ).2
  rw [Submodule.ker_mkQ]
  exact ⟨le_rfl,h⟩

end Geometry

section LinearTransport
variable {V V' F F' : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup F'] [Module ℝ F']

def transportMap (C : V ≃ₗ[ℝ] V') (D : F ≃ₗ[ℝ] F') (L : V →ₗ[ℝ] F) :
    V' →ₗ[ℝ] F' := D.toLinearMap.comp (L.comp C.symm.toLinearMap)

theorem transportMap_apply (C : V ≃ₗ[ℝ] V') (D : F ≃ₗ[ℝ] F')
    (L : V →ₗ[ℝ] F) (u : V) :
    transportMap C D L (C u) = D (L u) := by
  simp [transportMap]

theorem transport_kernel (C : V ≃ₗ[ℝ] V') (D : F ≃ₗ[ℝ] F')
    (L : V →ₗ[ℝ] F) (u : V) :
    C u ∈ LinearMap.ker (transportMap C D L) ↔ u ∈ LinearMap.ker L := by
  simp only [LinearMap.mem_ker, transportMap_apply]
  constructor
  · intro h
    apply D.injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

theorem transport_linear_classes (C : V ≃ₗ[ℝ] V') (D : F ≃ₗ[ℝ] F')
    (L : V →ₗ[ℝ] F) (u v : V) :
    transportMap C D L (C u) = transportMap C D L (C v) ↔ L u = L v := by
  rw [transportMap_apply,transportMap_apply]
  exact D.injective.eq_iff

theorem transport_criterion {X S : Type*} (z : X → V) (pi : X → S)
    (C : V ≃ₗ[ℝ] V') (D : F ≃ₗ[ℝ] F') (L : V →ₗ[ℝ] F) :
    (∀ x y, L (z x) = L (z y) ↔ pi x = pi y) ↔
    (∀ x y, transportMap C D L (C (z x)) = transportMap C D L (C (z y)) ↔
      pi x = pi y) := by
  constructor <;> intro h x y
  · rw [transport_linear_classes]; exact h x y
  · rw [← transport_linear_classes C D L]; exact h x y

end LinearTransport
end
end LTIntRelease.LTInt.P02
