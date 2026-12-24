/- Chapter 6, Section 6.5 of the paper: "What Is Read from the Record and What Is Recognized Anew".
Definitions 616, 617 and 618. The statements are in `Section05.lean`. -/
import LTIntRelease.Chapter06.Section04.Definitions

namespace LTIntRelease.LTInt.Ch6
open Finset
noncomputable section
universe u v

namespace Contrasts
variable {X C S₀ : Type u} [Fintype X] [Fintype C] [Fintype S₀] (D : Contrasts X C S₀)

/-! ### Definition 616. Tables of responses to the substitution -/

/-- `W_O(t, x, c) = G_{O,c}(Z^t(x))`: the response for the recipient `x` when the record of the class `t`
is substituted; `cont` is the composition `G_{O,c}` of the computation from the early boundary to `O`. -/
def response {𝒵 : Type*} [AddCommGroup 𝒵] [Module ℝ 𝒵] {E : Type*} (cont : C → 𝒵 → E) (Z : X → 𝒵)
    (t : Option S₀) (x : X) (c : C) : E := cont c (D.substituted Z t x)

/-- `O(x, c) = W_O(S(x), x, c)`: the natural table. -/
def natural {E : Type*} (W : Option S₀ → X → C → E) (x : X) (c : C) : E := W (some (D.S x)) x c

section Means
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (W : Option S₀ → X → C → E)

/-- `m_O(t, s', c)`: the recipient class mean. -/
def recipientMean (t : Option S₀) (s' : S₀) (c : C) : E := D.classMean (fun x => W t x c) s'

/-- `𝒱_O(t, c)`: the response to the record of the class `t`. -/
def valueResponse (t : Option S₀) (c : C) : E := D.mean fun x => W t x c

/-- The response to the own record, as a table of the prefix and the context. -/
def valueTable (x : X) (c : C) : E := D.valueResponse W (some (D.S x)) c

end Means

/-! ### Definition 617. Repeated recognition -/

section Recognition
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Option S₀ → X → C → E)

/-- `ρ_O(t) = ‖Q W_O(t, ·, ·)‖`: the repeated recognition for the record of the class `t`. The second
expression of the definition is `rho_sq`. -/
def rho (t : Option S₀) : ℝ := D.tnorm (D.Q (W t))

/-- `ρ̄_O`: the mean over the donor classes. -/
def rhoBar : ℝ := Real.sqrt (∑ s, D.mass s * D.rho W (some s) ^ 2)

/-- `ρ̂_O`: the mean with the weights `1 - π_s`. -/
def rhoHat : ℝ := Real.sqrt (∑ s, (1 - D.mass s) * D.rho W (some s) ^ 2)

/-- `ρ_O^max`: the largest repeated recognition, including deletion. -/
def rhoMax : ℝ := ⨆ t, D.rho W t

/-- `a_O = ‖Q O‖`: the size of the natural difference. -/
def size : ℝ := D.tnorm (D.Q (D.natural W))

/-- `a_O^val`: the size of the projection of the response to the record. -/
def valueSize : ℝ := D.tnorm (D.Q (D.valueTable W))

/-- The unit is formed from the value of the lower one with the accuracy `κ`. -/
def FormedFromValue (κ : ℝ) : Prop := D.rhoMax W ≤ κ

/-! ### Definition 618. Participation of the record -/

/-- `d_O = Q O / a_O`: the direction of the natural difference. -/
def direction : X → C → E := (D.size W)⁻¹ • D.Q (D.natural W)

/-- `j_O`: the participation of the record. -/
def participation : ℝ := tableInner D.μ D.ν (D.direction W) (D.Q (D.natural W) - D.Q (W none))

/-- `j_O^val`: the projection of the response to the record onto the natural direction. -/
def valueParticipation : ℝ := tableInner D.μ D.ν (D.direction W) (D.Q (D.valueTable W))

/-! ### The quantities of Theorem 621 -/

/-- `ε^swap`: the substitution error at the level of means. -/
def swapError (f : S₀ → C → E) : ℝ := Real.sqrt (∑ s, ∑ s', D.mass s * D.mass s' *
  D.cnorm (D.PC fun c => D.recipientMean W (some s) s' c - f s c) ^ 2)

/-- `δ_s`: the bound on the error of the mean response for the donor class `s`. -/
def meanError (f : S₀ → C → E) (s : S₀) : ℝ :=
  Real.sqrt ((1 - D.mass s) / D.mass s) * D.rho W (some s) +
    D.cnorm (D.PC fun c => D.recipientMean W (some s) s c - f s c)

end Recognition
end Contrasts

end
end LTIntRelease.LTInt.Ch6
