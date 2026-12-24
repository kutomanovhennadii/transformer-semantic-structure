/- Operational factorization and semantic capacity.
In the paper: Sections 3.4, 3.6, 4.2, 4.6.
Related paper statements: Theorem 269, Corollary 270, Theorem 273, Proposition 274, Theorem 296,
  Proposition 342, Remark 344, Theorem 421. -/
import LTIntRelease.Chapter04.Core.Core
import LTIntRelease.Chapter04.Core.Flag

namespace LTIntRelease.LTInt.P03

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rankOneResidual (ψ : E → ℝ) (u x : E) : E :=
  x + ψ x • u

/- Paper: Theorem 296 "Irreversible local collision and equality of the external function" (Section 3.6). -/
theorem rankOneResidual_zero (ψ : E → ℝ) (x : E) :
    rankOneResidual ψ 0 x = x := by
  simp [rankOneResidual]

/- Paper: Theorem 296 "Irreversible local collision and equality of the external function" (Section 3.6). -/
theorem rankOneResidual_collapse (ψ : E → ℝ) (a b c : E)
    (ha : ψ a = 0) (hb : ψ b ≠ 0) (hc : ψ c = 0) :
    let u : E := (ψ b)⁻¹ • (a - b)
    rankOneResidual ψ u a = a ∧
    rankOneResidual ψ u b = a ∧
    rankOneResidual ψ u c = c := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [rankOneResidual, ha]
  · rw [rankOneResidual, smul_smul, mul_inv_cancel₀ hb, one_smul]
    abel
  · simp [rankOneResidual, hc]

/- Paper: Theorem 296 "Irreversible local collision and equality of the external function" (Section 3.6);
   Proposition 342 "Operator criteria of equality" (Section 4.2);
   Remark 344 "Limit of the operator classification" (Section 4.2). -/
theorem collapse_no_left_inverse {A B : Type*} (F : A → B) {a b : A}
    (hne : a ≠ b) (h : F a = F b) :
    ¬ ∃ C : B → A, ∀ x, C (F x) = x := by
  rintro ⟨C,hC⟩
  apply hne
  exact (hC a).symm.trans ((congrArg C h).trans (hC b))

/- Paper: Theorem 296 "Irreversible local collision and equality of the external function" (Section 3.6). -/
theorem opposite_block_order_same_terminal {A : Type*} (F : A → A) :
    (fun x => id (F x)) = (fun x => F (id x)) := rfl

def anchorShear {A L : Type*} [Add L] (p : A → L) (x : A × L) : A × L :=
  (x.1, x.2 + p x.1)

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4);
   Theorem 421 "Consistent removal and mixed contrasts" (Section 4.6). -/
theorem anchorShear_comp {A L : Type*} [AddCommGroup L]
    (p q : A → L) (x : A × L) :
    anchorShear p (anchorShear q x) = anchorShear (p + q) x := by
  apply Prod.ext
  · rfl
  · change x.2 + q x.1 + p x.1 = x.2 + (p x.1 + q x.1)
    abel

/- Paper: Theorem 269 "The group of causal shifts and its complete invariant" (Section 3.4);
   Theorem 421 "Consistent removal and mixed contrasts" (Section 4.6). -/
theorem anchorShear_inverse {A L : Type*} [AddCommGroup L]
    (p : A → L) (x : A × L) :
    anchorShear (-p) (anchorShear p x) = x ∧
    anchorShear p (anchorShear (-p) x) = x := by
  constructor
  · apply Prod.ext
    · rfl
    · change x.2 + p x.1 + -(p x.1) = x.2
      abel
  · apply Prod.ext
    · rfl
    · change x.2 + -(p x.1) + p x.1 = x.2
      abel

/- Paper: Corollary 270 "The affine hull is not universal" (Section 3.4). -/
theorem three_point_nonaffine (f : ℝ → ℝ)
    (h : f 2 - f 1 ≠ f 1 - f 0) :
    ¬ ∃ a b : ℝ, f 0 = b ∧ f 1 = a+b ∧ f 2 = 2*a+b := by
  rintro ⟨a,b,h0,h1,h2⟩
  apply h
  linarith

/- Paper: Theorem 273 "Necessity of preserving the reading interface" (Section 3.4). -/
theorem outer_product_minor (a b u v : ℝ) :
    (a*u)*(b*v) - (a*v)*(b*u) = 0 := by ring

def squareZeroStep (B : E →ₗ[ℝ] E) (t : ℝ) (x : E) : E :=
  x + t • B x

/- Paper: Proposition 274 "Saturation under a causal linear action" (Section 3.4). -/
theorem squareZeroStep_comp (B : E →ₗ[ℝ] E)
    (h : ∀ x, B (B x) = 0) (s t : ℝ) (x : E) :
    squareZeroStep B s (squareZeroStep B t x) =
      squareZeroStep B (s+t) x := by
  simp only [squareZeroStep, map_add, map_smul, h, smul_zero, add_zero, add_smul]
  abel

/- Paper: Proposition 274 "Saturation under a causal linear action" (Section 3.4). -/
theorem squareZeroStep_inverse (B : E →ₗ[ℝ] E)
    (h : ∀ x, B (B x) = 0) (t : ℝ) (x : E) :
    squareZeroStep B (-t) (squareZeroStep B t x) = x ∧
    squareZeroStep B t (squareZeroStep B (-t) x) = x := by
  constructor
  · rw [squareZeroStep_comp B h]
    simp [squareZeroStep]
  · rw [squareZeroStep_comp B h]
    simp [squareZeroStep]

end
end LTIntRelease.LTInt.P03
