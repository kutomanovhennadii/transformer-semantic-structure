/- Operational factorization and semantic capacity.
In the paper: Section 3.6.
Related paper statements: Proposition 294, Corollary 297. -/
import Mathlib

/- The contrast operator and the linear-versus-exponential separation. Its kernel consists of functions constant on external observation classes and contains the constants. The image of linear reads under the contrast operator has dimension at most that of the state space. -/

namespace LTIntRelease.LTInt.P03R

variable {Ω Y S : Type*}

/- The contrast operator subtracts the function value at the class anchor from its value at the current point. -/

/- Paper: Proposition 294 "Contrast operator" (Section 3.6). -/
def contrastL (o : Ω → Ω) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f := fun ω => f ω - f (o ω)
  map_add' f g := by ext ω; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext ω; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem contrastL_apply (o : Ω → Ω) (f : Ω → ℝ) (ω : Ω) :
    contrastL o f ω = f ω - f (o ω) := rfl

/- For the kernel characterization, anchor o ω belongs to the class of ω and is shared by the entire class. -/

/- Paper: Proposition 294 "Contrast operator" (Section 3.6). -/
theorem contrastL_eq_zero_iff (Yf : Ω → Y) (o : Ω → Ω) (ho : ∀ ω, Yf (o ω) = Yf ω)
    (hcl : ∀ ω ω', Yf ω = Yf ω' → o ω = o ω') (f : Ω → ℝ) :
    contrastL o f = 0 ↔ ∀ ω ω', Yf ω = Yf ω' → f ω = f ω' := by
  constructor
  · intro h ω ω' hy
    have h1 := congrFun h ω
    have h2 := congrFun h ω'
    simp only [contrastL_apply, Pi.zero_apply, sub_eq_zero] at h1 h2
    rw [h1, h2, hcl ω ω' hy]
  · intro h
    ext ω
    simp only [contrastL_apply, Pi.zero_apply, sub_eq_zero]
    exact h _ _ (ho ω).symm

/- Constant functions belong to the kernel of the contrast operator. -/

/- Paper: Proposition 294 "Contrast operator" (Section 3.6). -/
theorem contrastL_const (o : Ω → Ω) (c : ℝ) : contrastL o (fun _ => c) = 0 := by
  ext ω; simp

variable [AddCommGroup S] [Module ℝ S]

/- Linear state reads: a functional l induces ω ↦ l (X ω). -/

def readings (X : Ω → S) : Module.Dual ℝ S →ₗ[ℝ] (Ω → ℝ) where
  toFun l := fun ω => l (X ω)
  map_add' l m := by ext ω; simp
  map_smul' c l := by ext ω; simp

/- The affinely accessible residual space has dimension at most that of the state space. -/

/- Paper: Corollary 297 "Linear-exponential gap" (Section 3.6). -/
theorem contrast_readings_finrank_le [FiniteDimensional ℝ S] (o : Ω → Ω) (X : Ω → S) :
    Module.finrank ℝ (LinearMap.range ((contrastL o).comp (readings X))) ≤
      Module.finrank ℝ S := by
  calc Module.finrank ℝ (LinearMap.range ((contrastL o).comp (readings X)))
      ≤ Module.finrank ℝ (Module.Dual ℝ S) := LinearMap.finrank_range_le _
    _ = Module.finrank ℝ S := Subspace.dual_finrank_eq

end LTIntRelease.LTInt.P03R

