/- Shared formal support for the paper results.
In the paper: Section 1.2.
Related paper statements: Definition 11. -/
import LTIntRelease.Support.LTabs.A03.Position
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace LTIntRelease.LTabs.A03
open scoped BigOperators Matrix
open NormedSpace
noncomputable section

abbrev RMat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/- Paper: Definition 11 "Positional interface" (Section 1.2). -/
def RelativeAction {G : Type*} [AddGroup G] {d : ℕ} (R : G → RMat d) : Prop :=
  R 0 = 1 ∧ ∀ x y, (R x)ᵀ * R y = R (y-x)

def OrthogonalMat {d : ℕ} (A : RMat d) : Prop :=
  Aᵀ * A = 1 ∧ A * Aᵀ = 1

/- Paper: Definition 11 "Positional interface" (Section 1.2). -/
theorem relative_orthogonal {G : Type*} [AddCommGroup G] {d : ℕ}
    (R : G → RMat d) (h : RelativeAction R) (x : G) :
    OrthogonalMat (R x) := by
  have hx : (R x)ᵀ * R x = 1 := by simpa [h.1] using h.2 x x
  have hn : (R x)ᵀ = R (-x) := by simpa [h.1] using h.2 x 0
  have hn' : (R (-x))ᵀ = R x := by rw [← hn,Matrix.transpose_transpose]
  refine ⟨hx,?_⟩
  simpa [← hn,hn',h.1] using h.2 (-x) (-x)

theorem relative_iff_add {G : Type*} [AddCommGroup G] {d : ℕ}
    (R : G → RMat d) :
    RelativeAction R ↔
      R 0 = 1 ∧ (∀ x, OrthogonalMat (R x)) ∧ ∀ x y, R (x+y)=R x*R y := by
  constructor
  · intro h
    refine ⟨h.1,relative_orthogonal R h,fun x y => ?_⟩
    have hh : (R x)ᵀ * R (x+y)=R y := by simpa [add_comm,add_assoc] using h.2 x (x+y)
    calc
      R (x+y) = R x * ((R x)ᵀ * R (x+y)) := by
        rw [← mul_assoc,(relative_orthogonal R h x).2,one_mul]
      _ = R x * R y := by rw [hh]
  · rintro ⟨h0,ho,ha⟩
    refine ⟨h0,fun x y => ?_⟩
    have he : R y = R x * R (y-x) := by rw [← ha]; exact congrArg R (by abel)
    rw [he,← mul_assoc,(ho x).1,one_mul]

def orthUnits {d : ℕ} (A : RMat d) (h : OrthogonalMat A) : (RMat d)ˣ :=
  ⟨A,Aᵀ,h.2,h.1⟩

theorem relative_int_power {d : ℕ} (R : ℤ → RMat d) (h : RelativeAction R) (i : ℤ) :
    R i = ↑((orthUnits (R 1) (relative_orthogonal R h 1))^i) := by
  let u : ℤ → (RMat d)ˣ := fun j => orthUnits (R j) (relative_orthogonal R h j)
  have h0 : u 0 = 1 := Units.ext h.1
  have ha : ∀ x y, u (x+y) = u x*u y := fun x y =>
    Units.ext (((relative_iff_add R).1 h).2.2 x y)
  have hnat : ∀ n : ℕ, u (n:ℤ) = (u 1)^n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ,ha,ih,pow_succ]
  have hneg : ∀ j, u (-j) = (u j)⁻¹ := by
    intro j
    apply eq_inv_of_mul_eq_one_left
    rw [← ha,neg_add_cancel,h0]
  have hi : u i = (u 1)^i := by
    obtain ⟨n,hn|hn⟩ := i.eq_nat_or_neg
    · subst i; simpa using hnat n
    · subst i; rw [hneg,hnat,zpow_neg,zpow_natCast]
  exact congrArg (fun x : (RMat d)ˣ => (x:RMat d)) hi

theorem finite_interval_power {d : ℕ} (M : ℕ) (R : ℕ → RMat d)
    (h0 : R 0 = 1) (ho : ∀ i ≤ M, OrthogonalMat (R i))
    (hr : ∀ i j, i ≤ j → j ≤ M → (R i)ᵀ * R j = R (j-i)) :
    ∀ k ≤ M, R k = R 1 ^ k := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have hh := hr k (k+1) (by omega) hk
    rw [show k+1-k=1 by omega] at hh
    calc
      R (k+1) = R k * ((R k)ᵀ * R (k+1)) := by
        rw [← mul_assoc,(ho k (by omega)).2,one_mul]
      _ = R 1 ^ (k+1) := by rw [hh,ih (by omega),pow_succ]

def conjugated {G : Type*} {d : ℕ} (C : (RMat d)ˣ) (R : G → RMat d) (x : G) : RMat d :=
  (C:RMat d) * R x * (↑C⁻¹:RMat d)

def transportedMetric {d : ℕ} (C : (RMat d)ˣ) : RMat d :=
  (↑C⁻¹:RMat d)ᵀ * (↑C⁻¹:RMat d)

theorem relative_transported {G : Type*} [AddCommGroup G] {d : ℕ}
    (C : (RMat d)ˣ) (R : G → RMat d) (h : RelativeAction R) (x y : G) :
    (conjugated C R x)ᵀ * transportedMetric C * conjugated C R y =
      transportedMetric C * conjugated C R (y-x) := by
  have hC : (↑C⁻¹:RMat d)*(C:RMat d)=1 := C.inv_val
  have ht : (C:RMat d)ᵀ*(↑C⁻¹:RMat d)ᵀ=1 := by
    rw [← Matrix.transpose_mul,hC,Matrix.transpose_one]
  unfold conjugated transportedMetric
  simp only [Matrix.transpose_mul]
  calc
    _ = (↑C⁻¹:RMat d)ᵀ * (R x)ᵀ *
        ((C:RMat d)ᵀ*(↑C⁻¹:RMat d)ᵀ) *
        ((↑C⁻¹:RMat d)*(C:RMat d)) * R y * (↑C⁻¹:RMat d) := by noncomm_ring
    _ = (↑C⁻¹:RMat d)ᵀ * R (y-x) * (↑C⁻¹:RMat d) := by
      rw [ht,hC,mul_one,mul_one,mul_assoc ((↑C⁻¹:RMat d)ᵀ) ((R x)ᵀ) (R y),h.2 x y]
    _ = _ := by
      rw [show (↑C⁻¹:RMat d)ᵀ * (↑C⁻¹:RMat d) *
        ((C:RMat d) * R (y-x) * (↑C⁻¹:RMat d)) =
        (↑C⁻¹:RMat d)ᵀ * ((↑C⁻¹:RMat d)*(C:RMat d)) *
        R (y-x) * (↑C⁻¹:RMat d) by noncomm_ring,hC,mul_one]

end
end LTIntRelease.LTabs.A03
