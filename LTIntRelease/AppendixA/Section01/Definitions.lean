/- Section A.1 (Finite interpolation): the factors of the composition estimate and the separating code of finite
prefixes. -/
import LTIntRelease.Chapter01.Section06.Definitions
import LTIntRelease.Support.LTabs.A11.Code
import LTIntRelease.Support.LTabs.A11.Projection

namespace LTIntRelease.LTInt.AppA
open Finset Ch1
noncomputable section

/-- The multiplier `A_ℓ` of the initial error: `A_0 = 1`, `A_{ℓ+1} = K_{ℓ+1} A_ℓ`. The operations are numbered from
zero, so `K ℓ` is the constant of the operation that leads from the boundary `ℓ` to the boundary `ℓ + 1`. -/
def initialMultiplier (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => K l * initialMultiplier K l

/-- The multiplier `B_ℓ` of the local error: `B_0 = 0`, `B_{ℓ+1} = 1 + K_{ℓ+1} B_ℓ`. -/
def localMultiplier (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => 1 + K l * localMultiplier K l

/-- The mean of the BOS indicator at the position `i`: `ν_i = 1 / (i + 1)`. -/
def bosMean (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

/-- The radius of the selector: `σ_j = 1 / ((j + 1)(j + 2))`. -/
def selectorRadius (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))

/-- The selector as a function of its argument `x`, with the center `c_j = 2 + ν_j`. -/
def selector (j : ℕ) (x : ℝ) : ℝ :=
  (max (x - (2 + bosMean j) + selectorRadius j) 0 - 2 * max (x - (2 + bosMean j)) 0 +
    max (x - (2 + bosMean j) - selectorRadius j) 0) / selectorRadius j

/-- The tokens of a word with BOS (`none`) at the position `0`. -/
def tokenAt {A : Type*} (w : List A) (i : ℕ) : Option A := if i = 0 then none else w[i - 1]?

open Classical in
/-- The value `H_{j,a}(u_i)` on the reference input whose tokens are `s`: the argument of the selector is
`x_{i,a} = ν_i + 2 t_{i,a}`. -/
def selectorValue {A : Type*} (s : ℕ → Option A) (j : ℕ) (a : A) (i : ℕ) : ℝ :=
  selector j (bosMean i + 2 * if s i = some a then 1 else 0)

/-- The code `b_{j,a}(w)`: the causal mean of the selectors at the last position of the word. The index `j : Fin k`
is the position `j + 1`. -/
def prefixCode {A : Type*} (k : ℕ) (w : List A) (j : Fin k) (a : A) : ℝ :=
  1 / ((w.length : ℝ) + 1) * ∑ i ∈ range (w.length + 1), selectorValue (tokenAt w) (j + 1) a i

end
end LTIntRelease.LTInt.AppA
