/- Section H.2 (Measures of the cache and their identification): Definition 847 and the tensor moments. A measure with
finite support is a finitely supported function; the tensor power of a key is represented by the multilinear form that
it defines through the inner product. -/
import Mathlib

namespace LTIntRelease.LTInt.AppH
open Finset
noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-! ### Definition 847. Measure representation of an already computed cache -/

/-- Definition 847. The scalar measure of multiplicities `μ = ∑ δ_{k_i}`. -/
def cacheMeasure {n : ℕ} (k : Fin n → K) : K →₀ ℝ := ∑ i, Finsupp.single (k i) 1

/-- Definition 847. The vector measure of sums of values `ν = ∑ v_i δ_{k_i}`. -/
def valueMeasure {n : ℕ} (k : Fin n → K) (v : Fin n → E) : K →₀ E := ∑ i, Finsupp.single (k i) (v i)

/-- Definition 847. The denominator `D(q) = ∫ e^{⟨q,k⟩} dμ(k)`. -/
def cacheD (μ : K →₀ ℝ) (q : K) : ℝ := μ.sum fun κ a => Real.exp (inner (𝕜 := ℝ) q κ) * a

/-- Definition 847. The numerator `N(q) = ∫ e^{⟨q,k⟩} dν(k)`. -/
def cacheN (ν : K →₀ E) (q : K) : E := ν.sum fun κ v => Real.exp (inner (𝕜 := ℝ) q κ) • v

/-- Definition 847. The normalized answer with the suffix terms `D_s`, `N_s`. -/
def cacheAnswer (D Ds : ℝ) (N Ns : E) : E := (D + Ds)⁻¹ • (N + Ns)

/-! ### Tensor moments -/

/-- The tensor power `k^{⊗ j}` as the form `(q_1, …, q_j) ↦ ∏ ⟨k, q_i⟩`. -/
def tensorForm (j : ℕ) (k : K) : ContinuousMultilinearMap ℝ (fun _ : Fin j => K) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap fun _ => innerSL ℝ k

/-- The tensor `k^{⊗ j} ⊗ v`. -/
def valueForm (j : ℕ) (k : K) (v : E) : ContinuousMultilinearMap ℝ (fun _ : Fin j => K) E :=
  (tensorForm j k).smulRight v

/-- The tensor moment of order `j` of the measure `μ` of a cache. -/
def scalarMoment {n : ℕ} (k : Fin n → K) (j : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin j => K) ℝ :=
  ∑ i, tensorForm j (k i)

/-- The tensor moment of order `j` of the measure `ν` of a cache. -/
def vectorMoment {n : ℕ} (k : Fin n → K) (v : Fin n → E) (j : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => K) E := ∑ i, valueForm j (k i) (v i)

end
end LTIntRelease.LTInt.AppH
